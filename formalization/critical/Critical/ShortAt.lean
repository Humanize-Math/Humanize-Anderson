import Critical.RecordStationary

/-! Section 13. Select the two times on one run of the masked process.
The positive inverse at w is obtained from the gap at the partial step.
The terminal inverse uses the same kinetic matrix. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a : ℝ} (b : Record.Band φ W N D ξ a) (w : ℝ)

structure ShortAt where
  m : ℕ
  stop : m ≤ b.layers.k
  principal : (b.atLayer 0).ref.D = (reference b.p).D
  run : ∀ ω, ∃ h : Run b.layers.layer ω b.layers.k b.layers.D b.layers.δ b.layers.B,
    h.a = reference b.p ∧
    (h.t m ≤ HeatSymbol.time (-Real.log w) ∧
      HeatSymbol.time (-Real.log w) ≤ (1+10*b.layers.δ/2)*h.t m) ∧
    (h.t b.layers.k ≤ HeatSymbol.time (b.β*N) ∧
      HeatSymbol.time (b.β*N) ≤ (1+10*b.layers.δ/2)*h.t b.layers.k)

namespace ShortAt
variable {b w} (y : ShortAt b w)

include y in
theorem evolution : PositiveEnd.Evolution b := by
  intro ω
  obtain ⟨h,ha,-,he⟩ := y.run ω
  exact ⟨h,ha,he⟩

def U := (b.atLayer y.m).V
def T (ω : Ω × ℝ) :=
  (reference b.p).screened (-Real.log w) ((b.atLayer y.m).A ω)

include y in
theorem base (ω : Ω × ℝ) (i : ℕ) (hi : i ≤ b.layers.k) :
    (b.atLayer i).ref.D = (reference b.p).D := by
  obtain ⟨p,-⟩ := y.run ω
  induction i with
  | zero => exact y.principal
  | succ i ih => exact (p.fixed i hi).symm.trans (ih (Nat.le_of_succ_le hi))

theorem apply (ω : Ω × ℝ) (v : UnitTorusDomain) :
    y.T ω v = (reference b.p).D v + (reference b.p).L (-Real.log w) (v:UnitTorusL2)
      + y.U ω (v:UnitTorusL2) := by
  rw [T,HeatSymbol.screened_apply,Sample.apply,y.base ω y.m y.stop,add_right_comm]
  rfl

theorem solve (ω : Ω × ℝ) :
    ∃ R, IsDomainInverse (y.T ω) R ∧
      ‖R‖ ≤ HeatSymbol.time (-Real.log w)/(10*b.layers.δ) := by
  obtain ⟨p,hp,⟨ht,hu⟩,-⟩ := y.run ω
  have hd : 0 < 10*b.layers.δ := mul_pos (by norm_num) b.layers.aux.1
  apply (b.atLayer y.m).solve ω ((reference b.p).L (-Real.log w))
    (div_pos (HeatSymbol.time_pos _) hd)
  intro u
  have he := p.evolution.at_radius y.stop ht hu u
  have hl (s : ℝ) : Screen.corr (reference b.p) (HeatSymbol.time s) =
      (reference b.p).L s := by
    rw [HeatSymbol.time,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [hp,Screen.level,hl] at he
  rw [LinearMap.add_apply,inner_add_left,Complex.add_re,div_mul_eq_mul_div,le_div_iff₀ hd,
    mul_comm _ (10*b.layers.δ)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (HeatSymbol.time_pos _),mul_comm _ (HeatSymbol.time _)] at he
  exact he

def G (ω : Ω × ℝ) := (y.solve ω).choose

theorem inverse (ω : Ω × ℝ) : IsDomainInverse (y.T ω) (y.G ω) :=
  (y.solve ω).choose_spec.1

theorem measurable : Measurable y.G :=
  (b.atLayer y.m).inverse_measurable ((reference b.p).L (-Real.log w)) y.inverse

theorem size (ω : Ω × ℝ) (hw : 0 < w) : ‖y.G ω‖ ≤ w^2/(10*b.layers.δ) := by
  have h : ‖y.G ω‖ ≤ HeatSymbol.time (-Real.log w)/(10*b.layers.δ) := (y.solve ω).choose_spec.2
  rw [HeatSymbol.time,neg_neg,Real.exp_log hw] at h
  exact h

end ShortAt

namespace PositiveEnd
def T (ω : Ω × ℝ) :=
  (reference b.p).screened (b.β*N) ((b.atLayer b.layers.k).A ω)

theorem adjoint (h : Evolution b) (ω : Ω × ℝ) :
    (inverse b ω).adjoint = inverse b ω := by
  have hi : IsDomainInverse ((sample b).A ω) (inverse b ω) := by
    have he : (sample b).A ω = T b ω :=
      LinearMap.ext (fun v => corrected_apply _ _ _ _ v)
    rw [he]
    exact inverse_spec b h ω
  ext x : 1
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (domainInverse_inner_symmetric hi ((sample b).symmetric ω) x v).symm

end PositiveEnd
end Critical.ShortTest
