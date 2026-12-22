import PaperAlignment.CommonPhiPriorReadout

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def responsePair (t d c : ℝ) (y : UnitTorusL2) (V R : UnitTorusOperator) :=
  t * (⟪y,(-V+V*R*V) y⟫_ℂ).re + d*(‖y - R (V y)‖^2 - c)

theorem continuous_pair (t d c : ℝ) (y : UnitTorusL2) :
    Continuous (fun p : UnitTorusOperator × UnitTorusOperator => responsePair t d c y p.1 p.2) := by
  have hh : Continuous (fun p : UnitTorusOperator × UnitTorusOperator => (-p.1+p.1*p.2*p.1) y) :=
    (continuous_fst.neg.add ((continuous_fst.mul continuous_snd).mul continuous_fst)).clm_apply
      continuous_const
  have hr : Continuous (fun p : UnitTorusOperator × UnitTorusOperator => y - p.2 (p.1 y)) :=
    continuous_const.sub (continuous_snd.clm_apply (continuous_fst.clm_apply continuous_const))
  exact (continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner hh))).add
    (continuous_const.mul ((hr.norm.pow 2).sub continuous_const))

theorem probe_formula (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) (z₀ : Space Ω) :
    let k := j-(u+1)
    let hk := (Nat.sub_le j (u+1)).trans_lt hj
    let f := (l.probe r).asLp
    let y := (h.earlier hj i z₀ u).heat ha.le f
    h.probeExcess ha J l hj i r u z =
      responsePair (a.grid.t (k+1)) ((10*q.setup.δ)*Shadow.weight (10*q.setup.δ) m.H J)
        (J*‖f‖^2) y (h.phase k z) (h.medium z k hk).step.R := by
  rfl

theorem probe_replay (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) {z z' : Space Ω}
    (he : h.phase (j-(u+1)) z = h.phase (j-(u+1)) z') :
    h.probeExcess ha J l hj i r u z = h.probeExcess ha J l hj i r u z' := by
  rw [h.probe_formula hj z ha J l i r u z,h.probe_formula hj z' ha J l i r u z,
    h.equal_medium ((Nat.sub_le _ _).trans_lt hj) he,he]

theorem probe_measurable [Nonempty Ω] (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) :
    Measurable (h.probeExcess ha J l hj i r u) := by
  let z₀ := Classical.arbitrary (Space Ω)
  let k := j-(u+1)
  have hk : k < a.grid.k := (Nat.sub_le _ _).trans_lt hj
  let f := (l.probe r).asLp
  let y := (h.earlier hj i z₀ u).heat ha.le f
  have hv : StronglyMeasurable (h.phase k) := h.allowed.phiStrongPre hₐ k
  have hh := continuous_pair (a.grid.t (k+1))
    ((10*q.setup.δ)*Shadow.weight (10*q.setup.δ) m.H J) (J*‖f‖^2) y
  exact (hh.comp_stronglyMeasurable (hv.prodMk (h.medium_strong hk))).measurable

end PhiPlane
end Critical.Shield.Prescribed
