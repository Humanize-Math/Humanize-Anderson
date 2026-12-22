import PaperAlignment.CommonPhiDelayedEnergy
import Critical.AlarmMoveTest

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

section
variable {t N : ℝ} (ht : 0 < t) (hn : 0 < N) (y : UnitTorus)

theorem filter_shift (v : UnitTorusL2) :
    Phi.operator hₐ ht hn (torusTranslationIsometry y v) =
      torusTranslationIsometry y (Phi.operator hₐ ht hn v) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [Phi.operator,torusFourierMultiplier_repr,Stay.repr_shift,Stay.repr_shift,
    torusFourierMultiplier_repr,mul_assoc]

theorem adjoint_shift (v : UnitTorusL2) :
    (Phi.operator hₐ ht hn).adjoint (torusTranslationIsometry y v) =
      torusTranslationIsometry y ((Phi.operator hₐ ht hn).adjoint v) := by
  apply ext_inner_right ℂ
  intro u
  obtain ⟨x,rfl⟩ := (torusTranslationIsometry y).surjective u
  rw [ContinuousLinearMap.adjoint_inner_left,filter_shift,
    LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

theorem insertion_shift {f g : C(UnitTorus,ℝ)} (hm : ∀ x, g x = f (x-y))
    (v : UnitTorusL2) :
    phiInsert a hₐ j g (torusTranslationIsometry y v) =
      torusTranslationIsometry y (phiInsert a hₐ j f v) := by
  let T := Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1
  change Screen.correction q.setup.M (τ) T (Screen.multiplication g)
    (torusTranslationIsometry y v) =
    torusTranslationIsometry y (Screen.correction q.setup.M (τ) T (Screen.multiplication f) v)
  simp only [T,Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    filter_shift,ShortTest.ShiftLayers.mask y hm,torusTranslateOperator_apply,
    LinearIsometryEquiv.symm_apply_apply,adjoint_shift,map_smul]

end

open private mask_move from Critical.AlarmMoveTest
variable (hm : MovingProbes m) {y : UnitTorus} {z' : Space Ω}

include hm in
theorem choice_shift (ht : Transports y (h.layer j z) (h.layer j z')) (x : UnitTorus) :
    (h.allowed.phiNode hₐ j).F z' (x+y) = (h.allowed.phiNode hₐ j).F z x := by
  unfold layer at ht
  let r := Real.sqrt (τ)
  have he : (m.probes r).run (h.stage j) (α₀) (τ) (m.C*(⌊n⌋₊:ℝ)*r) z' (x+y) =
      (m.probes r).run (h.stage j) (α₀) (τ) (m.C*(⌊n⌋₊:ℝ)*r) z x := by
    unfold Probes.run
    apply congrArg score
    funext l
    rw [hm r (Real.sqrt_pos.mpr (a.grid.pos _)),ht.reading (α₀) (a.grid.pos _)]
  unfold r at he
  unfold stage at he
  unfold stage at ht
  simp only [Allowed.phiNode,Method.rawTest,Probes.choice,he,ht.rayleigh (α₀) (a.grid.pos _)]

include hm in
theorem mask_shift {k : ℕ} (hk : k ≤ j)
    (hd : move y (m.data W φ h.allowed.data.i a.grid j z) =
      m.data W φ h.allowed.data.i a.grid j z')
    (ht : Transports y (h.layer k z) (h.layer k z')) (x : UnitTorus) :
    h.mask k z' x = h.mask k z (x-y) := by
  refine mask_move (h.allowed.phiNode hₐ k) m.d (Real.sqrt_pos.mpr (a.grid.pos (k+1)))
    (m.input W a.grid ⌊n⌋₊ k) (h.choice_shift z hm ht) ?_ x
  intro u
  rw [← m.jitter_data W φ h.allowed.data.i a.grid j hk z',← hd,
    ← m.jitter_data W φ h.allowed.data.i a.grid j hk z]
  rfl

end PhiPlane
end Critical.Shield.Prescribed
