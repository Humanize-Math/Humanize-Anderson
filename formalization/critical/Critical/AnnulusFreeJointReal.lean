import Critical.AnnulusStrongGood
import Critical.AnnulusFreeReality

/-! A perturbation by real Gaussian coordinates remains real after every insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance annularJointRealBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularJointRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularJointRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
 
private theorem multiplication_real (F : Field) (hf : ∀ x, conj (F x) = F x) :
    PreservesReal (multiplication F) := by
  intro f
  change unitTorusL2Conjugation (torusMultiplication F f) =
    torusMultiplication F (unitTorusL2Conjugation f)
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusMultiplication F f),
    unitTorusL2Conjugation_coe f,torusMultiplication_coe F f,
    torusMultiplication_coe F (unitTorusL2Conjugation f)] with x hx hy hz ht
  rw [hx,hz,ht,hy,map_mul,hf]

theorem real_increment (s : Gauge W φ m B A) (j : ℕ) (u : C(UnitTorus,ℝ)) :
    PreservesReal (s.update j u) := by
  let V := Complex.ofRealCLM.compLeftContinuousCompact UnitTorus u
  have hh : PreservesReal (multiplication V) := multiplication_real _ (fun x =>
    Complex.conj_ofReal (u x))
  exact (PreservesReal.heat
    (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable (s.grid.t (j+1))) (Seed.χ_range (s.grid.t (j+1)))).correction
    hh q.setup.M (s.grid.t (j+1))

theorem jet_real (v : Input) (Z : (ℕ → Ω) → Scales A) (j : ℕ) (z : ℕ → Ω) :
    PreservesReal (h.jet v Z j z) := by
  induction j with
  | zero =>
    change PreservesReal (h.initialJet v Z z)
    refine multiplication_real _ fun x => ?_
    simp only [rawJet,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,Complex.real_smul,retain_apply,map_add,map_sub,map_mul,
      Complex.conj_ofReal,map_one]
  | succ i ih =>
    exact ih.add (real_increment s i (h.maskRate i z v (h.jet v Z i z)))

theorem joint_real (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.good j z → ∀ d : H, PreservesReal (h.jointRate π j z d) := by
  induction j with
  | zero =>
    have hp := (h.observed π (Nat.zero_le _)).and (h.accurate 0)
    filter_upwards [hp] with z hz
    intro hs d
    obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
      (h.tape 0 z) (h.combined π 0 d)
    have l := h.leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
    rw [h.initial_range l hs.1 (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)]
    refine multiplication_real _ fun x => ?_
    let u := ((h.channels 0 0).lift (π 0 d)).val x
    change conj (-(w.2.1.2.1 • (u:ℂ))) = -(w.2.1.2.1 • (u:ℂ))
    rw [map_neg,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  | succ i ih =>
    filter_upwards [ih (Nat.le_of_succ_le hj),h.change_almost π (show i<s.grid.k from hj)]
      with z hz ht
    intro hs d
    obtain ⟨u,hu⟩ := ht (hs.2 i (Nat.lt_succ_self i)) d
    rw [hu]
    exact (hz ⟨hs.1,fun k hk => hs.2 k (Nat.lt_succ_of_lt hk)⟩ d).add (real_increment s i u)

end Room
end Gauge
end Critical.Shield.Method.Vary
