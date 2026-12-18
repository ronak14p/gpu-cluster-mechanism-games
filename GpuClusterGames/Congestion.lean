import Mathlib.Tactic

namespace GPU
noncomputable section
structure Link where
  a : ℝ
  b : ℝ
  slope : 0 ≤ a
  base : 0 ≤ b

def latency (l : Link) (x : ℝ) := l.a*x+l.b
def cost (l : Link) (x : ℝ) := x*latency l x
def phi (l : Link) (x : ℝ) := l.a*x*(x+1)/2+l.b*x

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
abbrev Profile (I R : Type) := I → R → Bool
def bit (b : Bool) : ℕ := if b then 1 else 0
def load (x : Profile I R) (r : R) := ∑ i, bit (x i r)
def bill (l : R → Link) (x : Profile I R) (i : I) :=
  ∑ r, (bit (x i r) : ℝ)*latency (l r) (load x r)
def total (l : R → Link) (x : Profile I R) := ∑ r, cost (l r) (load x r)
def potential (l : R → Link) (x : Profile I R) := ∑ r, phi (l r) (load x r)
def Nash (l : R → Link) (A : I → Set (R → Bool)) (x : Profile I R) :=
  (∀ i, x i ∈ A i) ∧ ∀ i, ∀ z ∈ A i, bill l x i ≤ bill l (Function.update x i z) i

variable (l : R → Link) (x y : Profile I R) (i : I) (z : R → Bool)

omit [DecidableEq I] in
theorem billSum : ∑ j, bill l x j = total l x := by
  unfold bill total cost
  rw [Finset.sum_comm]
  simp [load,Finset.sum_mul]

omit [Fintype R] in
theorem loadChange (r : R) :
    (load (Function.update x i z) r : ℝ) =
    (load x r : ℝ)-bit (x i r)+bit (z r) := by
  unfold load
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j => bit (x j r)) (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, bit (Function.update x i z j r) =
      ∑ j ∈ Finset.univ.erase i, bit (x j r) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e,Function.update_self]
  push_cast; ring

theorem exactPotential :
    potential l (Function.update x i z)-potential l x =
    bill l (Function.update x i z) i-bill l x i := by
  unfold potential bill
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [loadChange,Function.update_self]
  cases x i r <;> cases z r <;> norm_num [phi,bit,latency] <;> ring

def improves (l : R → Link) (y x : Profile I R) :=
  ∃ i z, y = Function.update x i z ∧ bill l y i < bill l x i

theorem descent (h : improves l y x) : potential l y < potential l x := by
  obtain ⟨j,w,rfl,e⟩ := h
  linarith [exactPotential l x j w]

theorem finiteImprovement : WellFounded (@improves I R _ _ _ l) := by
  classical
  let rel := fun a b : Profile I R => potential l a < potential l b
  have : IsTrans _ rel := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl rel := ⟨fun _ => lt_irrefl _⟩
  exact Subrelation.wf (fun {a b} h => descent l b a h)
    (Finite.wellFounded_of_trans_of_irrefl rel)

theorem pureExists (A : I → Set (R → Bool)) (h : ∀ j, (A j).Nonempty) :
    ∃ w, Nash l A w := by
  classical
  choose w hw using h
  let s := Finset.univ.filter (fun u : Profile I R => ∀ j, u j ∈ A j)
  obtain ⟨u,hu,e⟩ := Finset.exists_min_image s (potential l)
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  have f := (Finset.mem_filter.mp hu).2
  refine ⟨u,f,?_⟩
  intro j v hv
  have a : Function.update u j v ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro k
    by_cases eq : k = j
    · subst k; simpa using hv
    · simpa [eq] using f k
  linarith [e _ a,exactPotential l u j v]

theorem integerGap (m n : ℕ) :
    3*(n : ℝ)*(m+1) ≤ (m : ℝ)^2 + 5*(n : ℝ)^2 := by
  by_cases h : n = 0
  · subst n; norm_num
  by_cases e : n = 1
  · subst n
    push_cast
    rcases (show m ≤ 1 ∨ 2 ≤ m by omega) with a|a
    · have b : (m : ℝ) ≤ 1 := by exact_mod_cast a
      nlinarith
    · have b : (2 : ℝ) ≤ m := by exact_mod_cast a
      nlinarith
  have a : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  nlinarith [sq_nonneg (2*(m : ℝ)-3*n)]

theorem atomicSmooth (c : Link) (m n : ℕ) :
    3*(n : ℝ)*latency c (m+1) ≤ cost c m + 5*cost c n := by
  unfold cost latency
  nlinarith [mul_le_mul_of_nonneg_left (integerGap m n) c.slope,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) c.base,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) c.base]

theorem deviationBound :
    bill l (Function.update x i z) i ≤ ∑ r, (bit (z r) : ℝ)*latency (l r) (load x r+1) := by
  unfold bill
  apply Finset.sum_le_sum
  intro r _
  rw [loadChange,Function.update_self]
  cases z r <;> cases x i r <;> norm_num [bit,latency]; linarith [(l r).slope]

theorem atomicPoA {A : I → Set (R → Bool)} (h : Nash l A x) (f : ∀ j, y j ∈ A j) :
    2*total l x ≤ 5*total l y := by
  have d := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    (h.2 j _ (f j)).trans (deviationBound l x j (y j)))
  rw [billSum,Finset.sum_comm] at d
  simp only [← Finset.sum_mul,← Nat.cast_sum] at d
  have a := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    atomicSmooth (l r) (load x r) (load y r))
  simp only [Finset.sum_add_distrib,mul_assoc] at a
  unfold total at *
  unfold load at *
  simp only [← Finset.mul_sum] at a
  linarith

def flowCost (l : R → Link) (x : R → ℝ) := ∑ r, cost (l r) (x r)
def wardrop (l : R → Link) (S : Set (R → ℝ)) (x : R → ℝ) :=
  x ∈ S ∧ ∀ y ∈ S, ∑ r, (x r-y r)*latency (l r) (x r) ≤ 0

theorem fluidSmooth (c : Link) (m n : ℝ) (hm : 0 ≤ m) :
    4*n*latency c m ≤ cost c m+4*cost c n := by
  unfold cost latency
  nlinarith [mul_nonneg c.slope (sq_nonneg (m-2*n)),mul_nonneg hm c.base]

theorem fluidPoA {S : Set (R → ℝ)} {u v : R → ℝ} (h : wardrop l S u)
    (f : v ∈ S) (p : ∀ r, 0 ≤ u r) : 3*flowCost l u ≤ 4*flowCost l v := by
  have a : ∀ r, 3*cost (l r) (u r) ≤ 4*cost (l r) (v r) +
      4*((u r-v r)*latency (l r) (u r)) := by
    intro r
    have b := fluidSmooth (l r) _ (v r) (p r)
    unfold cost at *
    linarith
  have b := Finset.sum_le_sum (s := Finset.univ) (fun r _ => a r)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at b
  unfold flowCost; linarith [h.2 v f]

abbrev Node := Fin 3 × Bool
def linear (_ : Node) : Link := ⟨1,0,by norm_num,le_rfl⟩
def home (j : Fin 3) (r : Node) := decide (r.1 = j)
def cross (j : Fin 3) (r : Node) :=
  if r.2 then decide (r.1 = j+1) else decide (r.1 ≠ j)
def menu (j : Fin 3) : Set (Node → Bool) := {home j,cross j}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem crossNash : Nash linear menu cross := by
  constructor
  · intro j; simp [menu]
  intro j w hw
  simp only [menu,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · fin_cases j <;> simp only [bill,load,Fintype.sum_prod_type,Fin.sum_univ_succ] <;> simp +decide [bit,cross,home,Function.update] <;> norm_num [bill,linear,latency,load,Fintype.sum_prod_type,
      Fin.sum_univ_succ,bit,cross,home,Function.update,Fin.reduceFinMk]
  · simp

set_option maxHeartbeats 1000000 in
theorem sharpAtomic : total linear cross = 15 ∧ total linear home = 6 ∧
    (∀ w, (∀ j, w j ∈ menu j) → total linear home ≤ total linear w) := by
  have e : total linear cross = 15 ∧ total linear home = 6 := by
    simp only [total,load,Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp +decide [bit,cross,home]
    norm_num [total,cost,linear,latency,load,Fintype.sum_prod_type,
      Fin.sum_univ_succ,bit,cross,home,Fin.reduceFinMk]
  refine ⟨e.1,e.2,?_⟩
  intro w hw
  linarith [atomicPoA linear cross w crossNash hw,e.1,e.2]

def runCost (c x : ℝ) := x^2+c*(1-x)
def balance (c x : ℝ) := 0 ≤ x ∧ x ≤ 1 ∧
  (0 < x → x ≤ c) ∧ (x < 1 → c ≤ x)

variable {c t s : ℝ}
theorem fluidSplit (hc : 0 ≤ c) : balance c t ↔ t = min c 1 := by
  unfold balance; rw [min_def]; split <;> grind

theorem bestSplit (hu : t ≤ 1) :
    runCost c (min (c/2) 1) + (t-min (c/2) 1)^2 ≤ runCost c t := by
  unfold runCost; rw [min_def]; split <;> nlinarith

def envelope (c : ℝ) := if c ≤ 1 then 4/(4-c) else
  if c ≤ 2 then 4/(c*(4-c)) else 1

theorem fluidEnvelope (hc : 0 < c) (h : balance c t) :
    runCost c t / runCost c (min (c/2) 1) = envelope c := by
  rw [(fluidSplit hc.le).mp h]
  unfold envelope runCost
  split
  · rename_i e
    rw [min_eq_left e,min_eq_left (by linarith : c/2 ≤ 1)]
    have a : 0 < c-c^2/4 := by nlinarith
    have b : 0 < (c/2)^2+c*(1-c/2) := by linarith
    have d : 0 < 4-c := by linarith
    rw [div_eq_div_iff b.ne' d.ne']; ring
  · rename_i e
    rw [min_eq_right (by linarith : 1 ≤ c)]
    split
    · rename_i f
      rw [min_eq_left (by linarith : c/2 ≤ 1)]
      have b : 0 < (c/2)^2+c*(1-c/2) := by nlinarith
      have d : 0 < 4-c := by linarith
      rw [div_eq_div_iff b.ne' (mul_pos hc d).ne']; ring
    · rw [min_eq_right (by linarith : 1 ≤ c/2)]
      norm_num

theorem sharpFluid : balance 1 1 ∧ runCost 1 1 = 1 ∧
    runCost 1 (1/2) = 3/4 ∧ envelope 1 = 4/3 := by
  norm_num [balance,runCost,envelope]

def twoNash (c n : ℝ) :=
  (n = 0 ∨ n = 1 ∨ n = 2) ∧ (0 < n → n/2 ≤ c) ∧ (n < 2 → c ≤ (n+1)/2)
def twoCost (c n : ℝ) := n^2/2+(2-n)*c

theorem twoPhases (h : 1/2 ≤ c) : twoNash c t ↔
    (t = 0 ∧ c = 1/2) ∨ (t = 1 ∧ c ≤ 1) ∨ (t = 2 ∧ 1 ≤ c) := by
  unfold twoNash
  constructor
  · rintro ⟨e,f,g⟩
    rcases e with rfl|rfl|rfl <;> norm_num at * <;> try linarith
  · rintro (⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩) <;> norm_num <;> (first | linarith | constructor <;> linarith)

theorem twoBest (h : 1/2 ≤ c) :
    min (twoCost c 0) (min (twoCost c 1) (twoCost c 2)) = min (c+1/2) 2 := by
  norm_num [twoCost]; simp only [min_def]; split_ifs <;> linarith

theorem twoExtrema (h : 1/2 ≤ c) :
    let lo := if c ≤ 1 then (1 : ℝ) else 2
    let hi := if c < 1 then (1 : ℝ) else 2
    twoNash c lo ∧ twoNash c hi ∧ ∀ n, twoNash c n →
      twoCost c lo ≤ twoCost c n ∧ twoCost c n ≤ twoCost c hi := by
  simp only [twoPhases h,twoCost]
  split_ifs <;> norm_num <;> try linarith
  all_goals repeat' apply And.intro
  all_goals try linarith
  all_goals intro n; rintro (⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩) <;> constructor <;> linarith

end
end GPU
