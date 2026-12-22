import PaperAlignment.CommonPhiVaryBounds

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryInverseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


open RealAxis.HeatSymbol Method.Vary.Lens
namespace PhiPlane
variable {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)
local notation "α₀" => matrixHeat Gₐ hₐ

theorem moving_inverse {a b : ℕ → Operator} {D V : Operator}
    (hu : IsUnit V) (hc : Chord θ a b V D) :
    Chord θ (fun n => free.G * Ring.inverse (a n)) (fun n => free.G * Ring.inverse (b n))
      (free.G * Ring.inverse V) (-(free.G * Ring.inverse V * (D * Ring.inverse V))) := by
  obtain ⟨e,he⟩ := hu
  subst V
  have hi := hc.map (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) e)
  simp only [Ring.inverse_unit] at hi ⊢
  refine ⟨hc.ne,hi.fst.const_mul free.G,hi.snd.const_mul free.G,?_⟩
  have hh : Tendsto (fun n => (θ n)⁻¹ • (Ring.inverse (a n)-Ring.inverse (b n))) atTop
      (𝓝 (-((↑e⁻¹:Operator)*D*(↑e⁻¹:Operator)))) := hi.vel
  have hm := hh.const_mul free.G
  rw [mul_neg,←mul_assoc,←mul_assoc,mul_assoc _ D] at hm
  refine hm.congr fun n => ?_
  rw [mul_smul_comm,mul_sub]

theorem moving_denominator {a b u w : ℕ → Operator} {D V T R : Operator}
    {L : ℕ → Operator} {F : Operator}
    (hp : Chord θ a b V D) (hc : Chord θ u w T R) (hl : Tendsto L atTop (𝓝 F)) :
    Chord θ (fun n => Annular.denominator (a n) (L n) (u n))
      (fun n => Annular.denominator (b n) (L n) (w n))
      (Annular.denominator V F T) (D + R * free.G) := by
  refine ⟨hp.ne,hp.fst.add ((hc.fst.add hl).mul_const _),
    hp.snd.add ((hc.snd.add hl).mul_const _),?_⟩
  refine (hp.vel.add (hc.vel.mul_const free.G)).congr fun n => ?_
  rw [Annular.denominator,Annular.denominator,add_sub_add_comm,←sub_mul,
    add_sub_add_right_eq_sub,smul_add,smul_mul_assoc]

end PhiPlane
end Critical.Shield.Prescribed
