import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace GPU

structure Job where
  demand : ℝ
  vram : ℝ
  value : ℝ

structure Tier where
  speed : ℝ
  memory : ℝ
  capacity : ℝ

variable {I M : Type} [Fintype I] [Fintype M]

def feasible (j : I → Job) (g : M → Tier) (x : I → M → ℝ) :=
  (∀ i m, 0 ≤ x i m ∧ (x i m ≠ 0 → (j i).vram ≤ (g m).memory)) ∧
  (∀ i, ∑ m, x i m ≤ (j i).demand) ∧ ∀ m, ∑ i, x i m ≤ (g m).capacity

def throughput (g : M → Tier) (x : I → M → ℝ) (i : I) :=
  ∑ m, (g m).speed * x i m

def truthful (q t : ℝ → ℝ) :=
  ∀ v ≥ 0, ∀ w ≥ 0, v * q w - t w ≤ v * q v - t v

def rational (q t : ℝ → ℝ) := ∀ v ≥ 0, 0 ≤ v * q v - t v

def slope (q u : ℝ → ℝ) :=
  ∀ x ≥ 0, ∀ y ≥ x, (y-x)*q x ≤ u y-u x ∧ u y-u x ≤ (y-x)*q y

variable {q t u f : ℝ → ℝ}

theorem incentiveSlopes : truthful q t ↔ slope q (fun x => x*q x-t x) := by
  constructor
  · intro h x hx y hy
    constructor <;> nlinarith [h x hx y (hx.trans hy), h y (hx.trans hy) x hx]
  · intro h v hv w hw
    rcases le_total v w with e|e
    · nlinarith [(h v hv w e).2]
    · nlinarith [(h w hw v e).1]

theorem orderedService (h : slope q u) : MonotoneOn q (Set.Ici 0) := by
  intro x hx y _ hxy
  rcases hxy.eq_or_lt with e|e
  · exact le_of_eq (congrArg q e)
  exact le_of_mul_le_mul_left ((h x hx y hxy).1.trans (h x hx y hxy).2) (sub_pos.mpr e)

noncomputable def area (q : ℝ → ℝ) (v : ℝ) := ∫ z in (0 : ℝ)..v, q (max z 0)

theorem integralSlopes (h : MonotoneOn q (Set.Ici 0)) : slope q (area q) := by
  have m : Monotone (fun z => q (max z 0)) :=
    fun _ _ e => h (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _)) (max_le_max_right 0 e)
  intro x hx y hy
  unfold area
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (m.intervalIntegrable (a := 0) (b := x)) (m.intervalIntegrable (b := y)), add_sub_cancel_left]
  have l := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy
    (intervalIntegrable_const (c := q x)) m.intervalIntegrable
    (fun z hz => h (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (le_max_right z 0)) (hz.1.trans (le_max_left _ _)))
  have r := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy
    m.intervalIntegrable (intervalIntegrable_const (c := q y))
    (fun z hz => h (Set.mem_Ici.mpr (le_max_right z 0)) (Set.mem_Ici.mpr (hx.trans hy)) (max_le hz.2 (hx.trans hy)))
  simpa [intervalIntegral.integral_const, smul_eq_mul] using And.intro l r

theorem meshBound (hu : slope q u) (hf : slope q f) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    u (n*d)-u 0-(f (n*d)-f 0) ≤ d*(q (n*d)-q 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ)*d := by positivity
    have e : (n : ℝ)*d ≤ ↑(n+1 : ℕ)*d := by push_cast; nlinarith
    have a := (hu _ hn _ e).2
    have b := (hf _ hn _ e).1
    push_cast at a b ⊢
    linarith

theorem rentBound (hu : slope q u) (hf : slope q f) {v : ℝ} (hv : 0 ≤ v) :
    u v-u 0 ≤ f v-f 0 := by
  by_contra! e
  obtain ⟨n, hn⟩ := exists_nat_gt (v*(q v-q 0)/(u v-u 0-(f v-f 0)))
  have hp := sub_pos.mpr e
  have hq : q 0 ≤ q v := orderedService hu (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  have pos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg
    (mul_nonneg hv (sub_nonneg.mpr hq)) hp.le) hn
  have b := meshBound hu hf (div_nonneg hv pos.le) n
  rw [mul_div_cancel₀ _ pos.ne'] at b
  have c := mul_le_mul_of_nonneg_left b pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne'] at c
  nlinarith [(div_lt_iff₀ hp).mp hn]

theorem myerson (hq : ∀ v ≥ 0, 0 ≤ q v) :
    truthful q t ∧ rational q t ↔ MonotoneOn q (Set.Ici 0) ∧ t 0 ≤ 0 ∧
      ∀ v ≥ 0, t v = v*q v-area q v+t 0 := by
  rw [incentiveSlopes]
  constructor
  · rintro ⟨s,r⟩
    have m := orderedService s
    refine ⟨m, by simpa using r 0 le_rfl, ?_⟩
    intro v hv
    have a : area q 0 = 0 := by simp [area]
    linarith [rentBound s (integralSlopes m) hv, rentBound (integralSlopes m) s hv]
  · rintro ⟨m,h,e⟩
    have s := integralSlopes m
    constructor
    · intro x hx y hy
      constructor <;> linarith [(s x hx y hy).1,(s x hx y hy).2,e x hx,e y (hx.trans hy)]
    · intro v hv
      have a : area q 0 = 0 := by simp [area]
      nlinarith [(s 0 le_rfl v hv).1,e v hv,hq 0 le_rfl]

noncomputable def step (k a v : ℝ) := if k ≤ v then a else 0

theorem criticalPrice {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    truthful (step k a) (step k b) ∧ rational (step k a) (step k b) ↔ b = k*a := by
  constructor
  · rintro ⟨s,r⟩
    have h := r k hk.le
    simp [step] at h
    by_contra! e
    have lt : b < k*a := lt_of_le_of_ne (by linarith) e
    have z := s 0 le_rfl k hk.le
    simp [step,hk.not_ge] at z
    have pos : 0 < a := by by_contra! hn; nlinarith
    let v := (b+k*a)/(2*a)
    have hv : 0 ≤ v := div_nonneg (by nlinarith) (by positivity)
    have vk : v < k := (div_lt_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith)
    have w := s v hv k hk.le
    simp [step,vk.not_ge] at w
    have eq : v*(2*a) = b+k*a := div_mul_cancel₀ _ (by positivity)
    linarith
  · rintro rfl
    constructor
    · intro v _ w _
      unfold step
      split_ifs <;> nlinarith
    · intro v _
      unfold step
      split <;> nlinarith

variable {X : Type} {F : Set X} {Q O : X → ℝ} {x y : X} {v w H : ℝ}
def optimal (F : Set X) (Q O : X → ℝ) (v : ℝ) (x : X) :=
  x ∈ F ∧ ∀ y ∈ F, v*Q y+O y ≤ v*Q x+O x

def pivot (H : ℝ) (O : X → ℝ) (x : X) := H-O x

theorem tierEfficiency (h : optimal F Q O v x) (hy : y ∈ F) :
    v*Q y + O y - H ≤ v*Q x + O x - H := by linarith [h.2 y hy]

theorem pivotTruth (h : optimal F Q O v x) (k : optimal F Q O w y) :
    v*Q y-pivot H O y ≤ v*Q x-pivot H O x := by
  unfold pivot
  linarith [h.2 y k.1]

theorem pivotIR (h : optimal F Q O v x) (hy : y ∈ F) (z : Q y = 0) (e : O y = H) :
    0 ≤ v*Q x-pivot H O x := by
  unfold pivot
  have a := h.2 y hy
  rw [z,e] at a
  linarith

theorem pivotTransfers (h : ∀ z ∈ F, O z ≤ H) (hx : x ∈ F) :
    0 ≤ pivot H O x := sub_nonneg.mpr (h x hx)

theorem costRecovery (outside rest : I → ℝ) (C : ℝ) :
    C ≤ ∑ i, (outside i-rest i) ↔ C + ∑ i, rest i ≤ ∑ i, outside i := by
  rw [Finset.sum_sub_distrib,le_sub_iff_add_le]

theorem monopolyDeficit {C a : ℝ} (hc : 0 < C)
    (ir : rational (fun _ => a) t) (ic : truthful (fun _ => a) t) (hv : 0 ≤ v) :
    t v < C ∧ v*a-t v ≥ 0 := by
  exact ⟨by linarith [ir 0 le_rfl,ic v hv 0 le_rfl],by nlinarith [ir v hv]⟩

theorem sharingLoss {a b f : ℝ} (h : b ≤ a) (_hf : 0 ≤ f) (_hs : f ≤ 1/2) :
    (∀ z : ℝ, f ≤ z → z ≤ 1-f → a*z+b*(1-z) ≤ a-f*(a-b)) ∧
    a*(1-f)+b*f = a-f*(a-b) ∧ (a-f*(a-b) = a ↔ f = 0 ∨ a = b) := by
  refine ⟨fun z _ hz => by nlinarith,by ring,?_⟩
  rw [sub_eq_self,mul_eq_zero,sub_eq_zero]

theorem envyBoundary {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*(1-z) ≤ a*z ∧ b*z ≤ b*(1-z) ↔ z = 1/2 := by
  rw [mul_le_mul_iff_right₀ ha,mul_le_mul_iff_right₀ hb]
  constructor
  · rintro ⟨l,r⟩; linarith
  · intro h; constructor <;> linarith

noncomputable def gross (j : I → Job) (g : M → Tier) (a : I → M → ℝ) :=
  ∑ i, (j i).value * throughput g a i

theorem tierPivot [DecidableEq I] (j : I → Job) (g : M → Tier) (i : I)
    (a : I → M → ℝ) (ha : feasible j g a)
    (h : ∀ b, feasible j g b → gross j g b ≤ gross j g a) :
    optimal {b | feasible j g b} (fun b => throughput g b i)
      (fun b => ∑ k ∈ Finset.univ.erase i, (j k).value * throughput g b k) (j i).value a := by
  refine ⟨ha,?_⟩
  intro b hb
  have e := h b hb
  unfold gross at e
  rw [add_comm,add_comm ((j i).value * throughput g a i),
    Finset.sum_erase_add _ _ (Finset.mem_univ i),
    Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact e

theorem dropJob [DecidableEq I] (j : I → Job) (g : M → Tier) (i : I)
    (a : I → M → ℝ) (ha : feasible j g a) :
    feasible j g (Function.update a i (fun _ => 0)) ∧
    throughput g (Function.update a i (fun _ => 0)) i = 0 := by
  refine ⟨⟨?_,?_,?_⟩,by simp [throughput]⟩
  · intro k m
    by_cases e : k = i
    · simp [e]
    · simpa [e] using ha.1 k m
  · intro k
    by_cases e : k = i
    · subst k
      simpa using (Finset.sum_nonneg (s := Finset.univ) (fun m _ => (ha.1 i m).1)).trans
        (ha.2.1 i)
    · simpa [e] using ha.2.1 k
  · intro m
    apply le_trans _ (ha.2.2 m)
    apply Finset.sum_le_sum
    intro k _
    by_cases e : k = i
    · subst k; simpa using (ha.1 i m).1
    · simp [e]

theorem flatPayment (h : truthful q t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : q a = q b) : t a = t b := by
  have l := h a ha b hb
  have r := h b hb a ha
  rw [e] at l r
  linarith

theorem binaryTariff {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    truthful (step k a) t ∧ rational (step k a) t ↔
    t 0 ≤ 0 ∧ ∀ v ≥ 0, t v = t 0 + step k (k*a) v := by
  constructor
  · rintro ⟨ic,ir⟩
    have e : ∀ v ≥ 0, t v = t 0 + step k (t k-t 0) v := by
      intro v hv
      by_cases l : k ≤ v
      · simpa [step,l] using flatPayment ic hv hk.le (by simp [step,l])
      · simpa [step,l] using flatPayment ic hv le_rfl (by simp [step,l,hk.not_ge])
    have s : truthful (step k a) (step k (t k-t 0)) := by
      intro v hv w hw
      linarith [ic v hv w hw,e v hv,e w hw]
    have r : rational (step k a) (step k (t k-t 0)) := by
      intro v hv
      simpa [step,hk.not_ge] using s v hv 0 le_rfl
    rw [(criticalPrice hk ha).mp ⟨s,r⟩] at e
    exact ⟨by simpa using ir 0 le_rfl,e⟩
  · rintro ⟨z,e⟩
    obtain ⟨s,r⟩ := (criticalPrice hk ha).mpr rfl
    constructor
    · intro v hv w hw
      linarith [s v hv w hw,e v hv,e w hw]
    · intro v hv
      linarith [r v hv,e v hv]

end GPU
