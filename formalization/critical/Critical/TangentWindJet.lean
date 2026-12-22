import Critical.TangentWindForm

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Wind
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovWindJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "X" => PAM4D.Coordinates 4
variable {n p q : ℕ} {a b c r s w : ℝ} {f g : X → ℝ} {Q G : KineticMatrix}

theorem envelope (p : ℕ) (hQ : matrixCube Q (1/8)) (x : X) :
    weight x^p * Real.exp (-matrixForm Q x) ≤ (2*((p:ℝ)+1))^p := by
  let z := matrixForm Q x
  let y := z/((p:ℝ)+1)
  have he : squareSum x ≤ 2*z := by
    unfold z
    linarith only [(hQ.elliptic x).1]
  have hz : 0 ≤ z := by linarith only [he,squareSum_nonneg x]
  have hy : 0 ≤ y := by unfold y;positivity
  have ha : weight x ≤ 2*((p:ℝ)+1)*Real.exp y := by
    have hu : z = y*((p:ℝ)+1) := (div_mul_cancel₀ _ (by positivity : (p:ℝ)+1≠0)).symm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    unfold weight
    linarith only [hu,he,Nat.cast_nonneg (α:=ℝ) p]
  have hh : (p:ℝ)*y ≤ z := by
    have hu : z = y*((p:ℝ)+1) := (div_mul_cancel₀ _ (by positivity : (p:ℝ)+1≠0)).symm
    linarith only [hy,hu]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos x).le ha p)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hh))

def Jets : ℕ → ℝ → (X → ℝ) → Prop
  | 0, c, f => ∀ x, |f x| ≤ c
  | n+1, c, f => ∀ v, ∃ g, Step v f g ∧ Jets n (c*variation v) g

def coefficient (n : ℕ) : ℝ := 1+2^n*(16*2^(n+1)*2)

def factor : ℕ → ℕ → ℝ
  | 0, p => (2*((p:ℝ)+1))^p
  | n+1, p => factor n (p+2) * coefficient n

theorem factor_nonneg (n p : ℕ) : 0 ≤ factor n p := by
  induction n generalizing p with
  | zero => rw [factor];positivity
  | succ n ih =>
    rw [factor]
    exact mul_nonneg (ih _) (by unfold coefficient;positivity)

theorem Growth.jets (hQ : matrixCube Q (1/8)) (h : Growth p n c f) :
    Jets n (factor n p*c) (fun x => f x * Real.exp (-matrixForm Q x)) := by
  induction n generalizing f p c with
  | zero =>
    intro x
    rw [abs_mul,abs_of_pos (Real.exp_pos _),factor]
    exact (mul_le_mul_of_nonneg_right (h.base.2 x) (Real.exp_pos _).le).trans
      (by rw [mul_assoc,mul_comm _ c];exact mul_le_mul_of_nonneg_left (envelope p hQ x) h.base.1)
  | succ n ih =>
    intro v
    obtain ⟨g,hg,hg'⟩ := h.derivative v
    obtain ⟨d,hd,hd'⟩ := (Growth.core (n+1) hQ).derivative v
    let l := fun x => g x + (-1)*(f x*d x)
    have hl : Growth (p+2) n (coefficient n*c*variation v) l := by
      exact ((hg'.mono le_rfl (Nat.le_add_right p 2)).add ((h.lower.mul hd').scale (-1))).mono
        (le_of_eq (by unfold coefficient; rw [abs_neg,abs_one];ring)) le_rfl
    refine ⟨fun x => l x * Real.exp (-matrixForm Q x),?_,?_⟩
    · intro x
      have hh := (hg x).mul (hd x).neg.exp
      simp only [zero_smul,add_zero] at hh
      convert hh using 1
      unfold l
      ring
    · convert ih hl using 1
      rw [factor]; ring

end Critical.TwoLoop.Return.Difference.Fourth.Wind
