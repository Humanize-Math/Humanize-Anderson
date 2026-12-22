import FixedMass.ScreeningGap

/-! Appendix, positive corrections. Time is the square of the radius.
The form A may include a non-isotropic second order term. Only the free
cutoff multiplier changes while the masks are frozen. -/
noncomputable section
open PAM4D FixedMass
open scoped InnerProductSpace
namespace Critical.Screen
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev Form := UnitTorusDomain → ℝ
def mass (f : UnitTorusDomain) := ‖(f : UnitTorusL2)‖ ^ 2
theorem mass_nn (f : UnitTorusDomain) : 0 ≤ mass f := sq_nonneg _

/-- A is the difference of the physical form and the free reference form. -/
def energy (A : Form) {t : ℝ} (ht : 0 < t) (f : UnitTorusDomain) :=
  A f + (⟪(f : UnitTorusL2), screenedOperator 1 t zero_lt_one ht 0 f⟫_ℂ).re

def Gap (A : Form) {t : ℝ} (ht : 0 < t) (δ : ℝ) :=
  ∀ f, δ / t * mass f ≤ energy A ht f

variable {A B : Form} {t s δ : ℝ} {ht : 0 < t} {hs : 0 < s}

/-- Passage across a full or final partial interval. -/
theorem between (hd : 0 < δ) (hst : s ≤ t) (hstep : t ≤ (1+δ/2)*s)
    (h : Gap A hs (3*δ)) : Gap A ht δ := by
  intro f
  have hdrop := screenedOperator_re_inner_at_later_time (m := 1) zero_lt_one hs hst 0 f
  have he : energy A hs f - (4/s^2)*(t-s)*mass f ≤ energy A ht f := by
    unfold energy mass
    linarith only [hdrop]
  have hcoef : (4/s^2)*(t-s) ≤ 2*δ/s := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hs) hs]
    nlinarith only [mul_le_mul_of_nonneg_right hstep hs.le]
  have hc : δ/t ≤ 3*δ/s - (4/s^2)*(t-s) := by
    linear_combination div_le_div_of_nonneg_left hd.le hs hst + hcoef
  apply (mul_le_mul_of_nonneg_right hc (mass_nn f)).trans
  rw [sub_mul]
  exact (sub_le_sub_right (h f) _).trans he

/-- Low frequency detection. P is the squared norm after heat smoothing.
The second branch is used below the starting radius. -/
def Detect (t δ N Q P : ℝ) : Prop :=
  (∃ σ L low high : ℝ, 0 < σ ∧ 20*σ ≤ t ∧
    δ*N ≤ σ*Q+L ∧ L ≤ low+δ/4*high ∧ high ≤ N ∧ low/2 ≤ P) ∨
  (δ ≤ 1 ∧ N/4 ≤ P)

theorem Detect.bound {N Q P : ℝ} (h : Detect t δ N Q P)
    (hN : 0 ≤ N) (hd : 0 < δ) (ht : 0 < t)
    (hsmall : Q < 5*δ/t*N) : δ*N/4 ≤ P := by
  rcases h with ⟨σ,L,low,high,hσ,hle,he,hl,hh,hp⟩ | ⟨hle,hp⟩
  · have hq : σ*Q ≤ δ*N/4 := by
      apply (mul_le_mul_of_nonneg_left hsmall.le hσ.le).trans
      rw [← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ ht (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_right hle (mul_nonneg hd.le hN)]
    linarith only [he,hl,hp,hq,mul_le_mul_of_nonneg_left hh hd.le]
  · linarith only [mul_le_mul_of_nonneg_right hle hN,hp]

/-- At low energy the whole enlarged patch has mask one. The two
terms describe detection of the low frequencies and the resulting
positive quadratic form M₀/t · ‖Φ f‖². -/
structure Patch (A B : Form) {t : ℝ} (ht : 0 < t) (δ : ℝ) (f : UnitTorusDomain) : Prop where
  positive : energy A ht f ≤ energy B ht f
  low : energy A ht f < 5*δ/t*mass f → ∃ P M : ℝ, 12 ≤ M ∧
    Detect t δ (mass f) (energy A ht f) P ∧
    energy A ht f + M/t*P ≤ energy B ht f

theorem Patch.raise {f : UnitTorusDomain} (p : Patch A B ht δ f) (hd : 0 < δ) :
    4*δ/t*mass f ≤ energy B ht f ∨
      energy A ht f + 3*δ/t*mass f ≤ energy B ht f := by
  by_cases h : energy A ht f < 5*δ/t*mass f
  · right
    obtain ⟨P,M,hM,hp,he⟩ := p.low h
    have hh := hp.bound (mass_nn f) hd ht h
    apply le_trans _ he
    apply add_le_add_left
    calc
      _ = 12/t*(δ*mass f/4) := by ring
      _ ≤ M/t*P := mul_le_mul (div_le_div_of_nonneg_right hM ht.le) hh
        (by have := mass_nn f; positivity) (div_nonneg (by linarith) ht.le)
  · left
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ht.le)
      (mass_nn f)).trans ((le_of_not_gt h).trans p.positive)

/-- Square partition and the nonlocal IMS error. -/
def Partition (A B : Form) {t : ℝ} (ht : 0 < t) (δ : ℝ) :=
  ∀ f, ∃ (n : ℕ) (u : Fin n → UnitTorusDomain),
    (∑ j, mass (u j)) = mass f ∧
    (∑ j, energy B ht (u j)) - δ/t*mass f ≤ energy B ht f ∧
    ∀ j, Patch A B ht δ (u j)

theorem restored (hd : 0 < δ) (h : Gap A ht δ) (p : Partition A B ht δ) :
    Gap B ht (3*δ) := by
  intro f
  obtain ⟨n,u,hm,hi,hp⟩ := p f
  exact gap_of_localized_forms Finset.univ (mass f) (energy B ht f) δ t
    (fun j => mass (u j)) (fun j => energy A ht (u j)) (fun j => energy B ht (u j))
    hm hi (fun j _ => h (u j)) (fun j _ => (hp j).raise hd)

structure Chain (A : ℕ → Form) (time : ℕ → ℝ) (δ : ℝ) (k : ℕ) : Prop where
  positive : ∀ i, 0 < time i
  initial : Gap (A 0) (positive 0) (3*δ)
  step : ∀ i < k, time i ≤ time (i+1) ∧ time (i+1) ≤ (1+δ/2)*time i ∧
    Partition (A i) (A (i+1)) (positive (i+1)) δ

variable {F : ℕ → Form} {time : ℕ → ℝ} {k : ℕ}
theorem Chain.post (c : Chain F time δ k) (hd : 0 < δ) :
    ∀ i ≤ k, Gap (F i) (c.positive i) (3*δ) := by
  intro i hi
  induction i with
  | zero => exact c.initial
  | succ i ih =>
    obtain ⟨hle,hs,p⟩ := c.step i hi
    exact restored hd (between hd hle hs (ih (Nat.le_of_succ_le hi))) p

theorem Chain.final (c : Chain F time δ k) (hd : 0 < δ)
    (hlo : time k ≤ t) (hhi : t ≤ (1+δ/2)*time k) :
    Gap (F k) ht δ := between hd hlo hhi (c.post hd k le_rfl)
end Critical.Screen
