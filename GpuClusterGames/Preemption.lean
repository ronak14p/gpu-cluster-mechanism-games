import Mathlib.Tactic

namespace GPU
noncomputable section
def rate (p d k : ℝ) := 1-d-p*k
def spot (p d k g r u : ℝ) := (g*r+p*u)/rate p d k
def margin (p d k g r : ℝ) := r*(1-g-d-p*k)

variable {p d k g r u b a L : ℝ}

theorem usefulWork : (1-p)*(1-d)+p*(1-d-k) = rate p d k := by
  unfold rate; ring

theorem completionBill (h : 0 < rate p d k) (work : ℝ) :
    work * spot p d k g r u = work / rate p d k * (g*r+p*u) ∧
    work / rate p d k * rate p d k = work := by
  unfold spot
  exact ⟨by ring,div_mul_cancel₀ _ h.ne'⟩

theorem tierChoice (h : 0 < rate p d k) (hp : 0 < p) :
    spot p d k g r u ≤ r ↔ u ≤ margin p d k g r / p := by
  rw [spot,div_le_iff₀ h,le_div_iff₀ hp]
  unfold rate margin; constructor <;> intro <;> linarith

theorem strictChoice (h : 0 < rate p d k) (hp : 0 < p) :
    spot p d k g r u < r ↔ u < margin p d k g r / p := by
  rw [spot,div_lt_iff₀ h,lt_div_iff₀ hp]
  unfold rate margin; constructor <;> intro <;> linarith

theorem tierNash {I : Type} (U : I → ℝ) (S : I → Bool)
    (h : 0 < rate p d k) (hp : 0 < p) :
    (∀ i, ∀ t : Bool, (if S i then spot p d k g r (U i) else r) ≤
      (if t then spot p d k g r (U i) else r)) ↔
    ∀ i, if S i then U i ≤ margin p d k g r / p else margin p d k g r / p ≤ U i := by
  apply forall_congr'
  intro i
  cases S i
  · simp [Bool.forall_bool,← not_lt,strictChoice h hp]
  · simp [Bool.forall_bool,tierChoice h hp]

theorem lossBarrier (hr : 0 < r) (hp : 0 < p) (h : 0 < rate p d k) :
    (∀ u ≥ 0, r ≤ spot p d k g r u) ↔ 1-g ≤ d+p*k := by
  simp only [← not_lt,strictChoice h hp]
  simp only [not_lt]
  constructor
  · intro s
    have z := (div_le_iff₀ hp).mp (s 0 le_rfl)
    unfold margin at z
    nlinarith
  · intro s u hu
    rw [div_le_iff₀ hp]
    unfold margin
    nlinarith

def rebatePayoff (cut b u report : ℝ) := if report ≤ cut then b-u else 0

theorem rebateIC {cut : ℝ} (hc : 0 ≤ cut) :
    (∀ u ≥ 0, ∀ w ≥ 0, rebatePayoff cut b u w ≤ rebatePayoff cut b u u) ↔ b = cut := by
  constructor
  · intro s
    have h := s cut hc (cut+1) (by linarith)
    simp [rebatePayoff,show ¬cut+1 ≤ cut by linarith] at h
    by_contra! e
    have l : cut < b := by grind
    have z := s ((cut+b)/2) (by linarith) cut hc
    simp [rebatePayoff,show ¬(cut+b)/2 ≤ cut by linarith] at z
    linarith
  · rintro rfl u _ w _
    unfold rebatePayoff
    split_ifs <;> linarith

theorem rebateIR : 0 ≤ rebatePayoff b b u u := by
  unfold rebatePayoff; split <;> linarith

def viable (p d k g r a L b : ℝ) :=
  0 < rate p d k ∧ L ≤ b ∧ g*r+p*b < r*rate p d k ∧
  ∀ u : ℝ, L ≤ u → u ≤ b → 0 < p*(a-u)

theorem gainWindow (hp : 0 < p) :
    viable p d k g r a L b ↔
    0 < rate p d k ∧ L ≤ b ∧ b < margin p d k g r/p ∧ b < a := by
  unfold viable margin rate
  rw [lt_div_iff₀ hp]
  constructor
  · rintro ⟨h,l,c,z⟩
    exact ⟨h,l,by linarith,by nlinarith [z b l le_rfl]⟩
  · rintro ⟨h,l,c,z⟩
    exact ⟨h,l,by linarith,fun u _ e => mul_pos hp (by linarith)⟩

theorem windowExists (hp : 0 < p) :
    (∃ b, viable p d k g r a L b) ↔
    0 < rate p d k ∧ L < a ∧ p*L < margin p d k g r := by
  simp only [gainWindow hp,lt_div_iff₀ hp]
  constructor
  · rintro ⟨b,h,l,c,z⟩
    exact ⟨h,by linarith,by nlinarith⟩
  · rintro ⟨h,z,c⟩
    exact ⟨L,h,le_rfl,by linarith,z⟩

theorem hazardFrontier (hs : 0 < r*k+L) :
    p*L < margin p d k g r ↔ p < r*(1-g-d)/(r*k+L) := by
  rw [lt_div_iff₀ hs]
  unfold margin; constructor <;> intro <;> linarith

end
end GPU
