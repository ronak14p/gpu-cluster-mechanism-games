import GpuClusterGames.Allocation
import GpuClusterGames.Preemption
import GpuClusterGames.Congestion

namespace GPU
noncomputable section
variable {R : Type} [Fintype R] (l : R → Link) {S : Set (R → ℝ)} {x y : R → ℝ}

def marginal (c : Link) : Link := ⟨2*c.a,c.b,by linarith [c.slope],c.base⟩

theorem marginalExpansion (c : Link) (u v : ℝ) :
    latency (marginal c) u = latency c u+c.a*u ∧
    cost c v-cost c u = (v-u)*latency (marginal c) u+c.a*(v-u)^2 := by
  unfold cost latency marginal; constructor <;> ring

theorem tollGap (h : wardrop (marginal ∘ l) S x) (f : y ∈ S) :
    flowCost l x + ∑ r, (l r).a*(y r-x r)^2 ≤ flowCost l y := by
  have d : ∀ r, cost (l r) (x r)+(l r).a*(y r-x r)^2 =
      cost (l r) (y r)+(x r-y r)*latency ((marginal ∘ l) r) (x r) := by
    intro r
    simp only [Function.comp_apply]
    linarith [(marginalExpansion (l r) (x r) (y r)).2]
  unfold flowCost
  rw [← Finset.sum_add_distrib,Finset.sum_congr rfl (fun r _ => d r),
    Finset.sum_add_distrib]
  exact add_le_of_nonpos_right (h.2 y f)

theorem tollOptimal (h : wardrop (marginal ∘ l) S x) (f : y ∈ S) :
    flowCost l x ≤ flowCost l y :=
  le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun r _ =>
    mul_nonneg (l r).slope (sq_nonneg (y r-x r)))) (tollGap l h f)

theorem tollRatio (h : wardrop (marginal ∘ l) S x) (f : y ∈ S)
    (opt : ∀ z ∈ S, flowCost l y ≤ flowCost l z) (hp : 0 < flowCost l y) :
    flowCost l x / flowCost l y = 1 := by
  rw [le_antisymm (tollOptimal l h f) (opt x h.1),div_self hp.ne']

def friction (rho tau : ℝ) := rho/2+tau

theorem migrationPeak {rho tau : ℝ} (_hs : 1 ≤ rho) (_ht : 0 ≤ tau) :
    envelope (friction rho tau) ≤ 4/3 ∧
    (envelope (friction rho tau) = 4/3 ↔ rho+2*tau = 2) := by
  unfold envelope friction
  split
  · have e : 0 < 4-(rho/2+tau) := by linarith
    rw [div_le_iff₀ e,div_eq_iff e.ne']
    constructor
    · linarith
    · constructor <;> intro <;> linarith
  · split
    · have e : 3 < (rho/2+tau)*(4-(rho/2+tau)) := by
        nlinarith [mul_pos (show 0 < rho/2+tau-1 by linarith)
          (show 0 < 3-(rho/2+tau) by linarith)]
      have a := (show (0 : ℝ) < 3 by norm_num).trans e
      rw [div_le_iff₀ a,div_eq_iff a.ne']
      constructor
      · linarith
      · constructor <;> intro <;> linarith
    · constructor
      · norm_num
      · constructor <;> intro <;> linarith

theorem migrationTie : friction (3/2) (1/4) = 1 ∧ twoNash 1 1 ∧ twoNash 1 2 ∧
    twoCost 1 2 / twoCost 1 1 = 4/3 ∧ twoCost 1 1 = 3/2 := by
  norm_num [friction,twoNash,twoCost]

theorem rebateBoundary :
    rate (1/4) (1/8) (1/2) = 3/4 ∧
    margin (1/4) (1/8) (1/2) (1/2) 4 / (1/4) = 4 ∧
    spot (1/4) (1/8) (1/2) (1/2) 4 1 = 3 ∧
    viable (1/4) (1/8) (1/2) (1/2) 4 5 1 3 ∧
    ¬ viable (1/4) (1/8) (1/2) (1/2) 4 5 1 4 := by
  norm_num [gainWindow (by norm_num : (0 : ℝ) < 1/4),spot,rate,margin]

theorem budgetWitness : pivot 0 (fun _ : Unit => 0) () < 1 ∧
    pivot 1 (fun _ : Unit => 0) () = 1 ∧
    (3 : ℝ)-(1/2)*(3-1) = 2 := by norm_num [pivot]

variable {X : Type} {F : Set X} {Q O : X → ℝ} {z w : X}
  {v H p d k g r a b L u : ℝ}

def settlement (H : ℝ) (O : X → ℝ) (z : X) (charge : ℝ) :=
  pivot H O z-charge

theorem inclusiveIR (h : optimal F Q O v z) (f : w ∈ F) (hz : Q w = 0)
    (e : O w = H) (charge : ℝ) :
    0 ≤ v*Q z-charge-settlement H O z charge ∧
    (0 ≤ settlement H O z charge ↔ charge ≤ pivot H O z) := by
  unfold settlement
  exact ⟨by linarith [pivotIR h f hz e],sub_nonneg⟩

theorem jointTruth {v' : ℝ} (h : optimal F Q O v z) (h' : optimal F Q O v' w)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hu : 0 ≤ u) (report : ℝ) (hr : 0 ≤ report)
    (charge charge' : ℝ) :
    v*Q w-charge'-settlement H O w charge'+p*rebatePayoff b b u report ≤
    v*Q z-charge-settlement H O z charge+p*rebatePayoff b b u u := by
  unfold settlement
  linarith [pivotTruth (H := H) h h',mul_le_mul_of_nonneg_left
    ((rebateIC hb).mpr rfl u hu report hr) hp]

theorem stableCluster (h : optimal F Q O v z) (f : w ∈ F) (hz : Q w = 0)
    (e : O w = H) (route : wardrop (marginal ∘ l) S x) (fy : y ∈ S)
    (hp : 0 < p) (win : viable p d k g r a L b) (low : L ≤ u) (acc : u ≤ b)
    (charge : ℝ) :
    0 ≤ v*Q z-charge-settlement H O z charge+p*rebatePayoff b b u u ∧
    v*Q w+O w-flowCost l y < v*Q z+O z-flowCost l x+p*(a-u) := by
  constructor
  · exact add_nonneg (inclusiveIR h f hz e charge).1 (mul_nonneg hp.le rebateIR)
  · linarith [h.2 w f,tollOptimal l route fy,win.2.2.2 u low acc]

theorem fundingFrontier {B C : ℝ} (hp : 0 < p) :
    (∃ b, viable p d k g r a L b ∧ C+p*b ≤ B) ↔
    0 < rate p d k ∧ L < a ∧ p*L < margin p d k g r ∧ C+p*L ≤ B := by
  constructor
  · rintro ⟨b,h,e⟩
    obtain ⟨s,t,m⟩ := (windowExists hp).mp ⟨b,h⟩
    exact ⟨s,t,m,by nlinarith [h.2.1]⟩
  · rintro ⟨s,t,m,e⟩
    exact ⟨L,(gainWindow hp).mpr ⟨s,le_rfl,(lt_div_iff₀ hp).mpr (by linarith),t⟩,e⟩

def pairLink (j : Bool) : Link := if j then ⟨1,0,by norm_num,le_rfl⟩
  else ⟨0,1,le_rfl,by norm_num⟩
def splitFlow (t : ℝ) (j : Bool) := if j then t else 1-t
def splits := splitFlow '' Set.Icc 0 1

theorem networkWitness : wardrop pairLink splits (splitFlow 1) ∧
    wardrop (marginal ∘ pairLink) splits (splitFlow (1/2)) ∧
    flowCost pairLink (splitFlow 1) / flowCost pairLink (splitFlow (1/2)) = 4/3 := by
  have a : splitFlow 1 ∈ splits := ⟨1,by norm_num,rfl⟩
  have b : splitFlow (1/2) ∈ splits := ⟨1/2,by norm_num,rfl⟩
  refine ⟨⟨a,?_⟩,⟨b,?_⟩,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    norm_num [splitFlow,pairLink,latency]
  · rintro _ ⟨t,_,rfl⟩
    norm_num [splitFlow,pairLink,latency,marginal]; linarith
  · norm_num [flowCost,splitFlow,pairLink,latency,cost]

theorem twoPeak {c n : ℝ} (hc : 1/2 ≤ c) (h : twoNash c n) :
    3*twoCost c n ≤ 4*min (c+1/2) 2 ∧
    (3*twoCost c n = 4*min (c+1/2) 2 ↔ c = 1 ∧ n = 2) := by
  rcases (twoPhases hc).mp h with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
    unfold twoCost <;> rw [min_def] <;> split <;> norm_num <;>
    repeat' first | apply And.intro | apply Iff.intro | (intro he) | linarith

end
end GPU
