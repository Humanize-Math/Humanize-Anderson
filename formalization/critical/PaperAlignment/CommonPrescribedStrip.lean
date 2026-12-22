import PaperAlignment.CommonPrescribedMeasured
import PaperAlignment.CommonPrescribedShot
import Critical.MeterBasis

/-! The cutoff length is free to vary inside a single fixed strip.
All decisions use the prescribed matrix.  Neither the mesh nor the
auxiliary-field width depends on the moving bare symbol. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact Alarm
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

structure Allowed (a : Gauge W φ m B n) (L : ℝ) (x : State) : Prop where
  pos : 0 < L
  inside : Inside L x
  principal : ‖kinetic x‖ ≤ 1/16
  clip : a.startTime * (|x.1 - 1| + B * Real.exp (2*L)) ≤ 1/8

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

def data := record h.pos x

def base := Seed.sample φ (Seed.copy W 0) B h.data.i h.data.c h.data.kinetic

def strip : Course (Space Ω) m :=
  let α := matrixHeat Gₐ hₐ
  let f := m.rawRule W a.grid α ⌊n⌋₊
  ⟨h.data.i,h.data.i.y*Real.sqrt Gₐ.det/L-1,n,_,a.grid,α,
    fun j => (((f.flow a.grid a.rolling_good.2.1.1 h.base).layer h.base j).start)⟩

theorem cube : matrixCube h.data.G (1/8) := matrixCube_of_upper h.data.symm h.data.cube

theorem standard : Principal h.data.kinetic := by
  apply recorded_principal
  rw [data,(values h.pos x h.inside).2.2]
  exact Trajectory.Body.cube _ h.principal

theorem bounded_input (z : Space Ω) : a.startTime*‖h.base.V z‖ ≤ 1/8 := by
  refine (mul_le_mul_of_nonneg_left (Seed.size φ (Seed.copy W 0) (a.start 0).hb h.data.i
    h.data.c h.data.kinetic z) a.startTime_pos.le).trans ?_
  rw [data,(values h.pos x h.inside).1,div_eq_mul_inv,← one_div,Seed.inv_sq,record_length]
  exact h.clip

theorem bounded {j : ℕ} (hj : j ≤ a.grid.k) (z : Space Ω) :
    ‖((h.strip hₐ).pre j).V z‖ ≤ q.setup.potential/a.startTime := by
  let α := matrixHeat Gₐ hₐ
  let f := m.rawRule W a.grid α ⌊n⌋₊
  let flow := f.flow a.grid a.rolling_good.2.1.1 h.base
  let u := flow.run h.base z h.standard (h.bounded_input z) a.rolling_good
    (Frozen.reference_geometry m a.grid h.cube a.rolling_good.2.1.1 h.base hₐ f
      (m.input W a.grid _) (fun _ _ => rfl) a.width rfl
      (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _) z)
  exact Alarm.amplitude u j hj

theorem lower {j : ℕ} (hj : j ≤ a.grid.k) (z : Space Ω) {t : ℝ}
    (ht : a.grid.t j ≤ t) (hu : t ≤ (1+10*q.setup.δ/2)*a.grid.t j) :
    Screen.Lower (matrixHeat Gₐ hₐ) (Screen.form (((h.strip hₐ).pre j).A z)) t
      (10*q.setup.δ) :=
  Frozen.reference_gap W m a.grid h.cube a.rolling_good.2.1.1 hₐ h.base a.width
    a.rolling_good rfl h.standard (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _)
    z (h.bounded_input z) j hj t ht hu

def view {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) :
    Exposure (Space Ω) hₐ s (10*q.setup.δ) where
  bare := (h.strip hₐ).pre j
  pos := mul_pos (by norm_num) q.setup.pos
  lower z := by
    let e := a.grid.onArc hj hs
    have hh := h.lower hₐ hj z (t := time (- -s)) e.before e.after
    rw [neg_neg] at hh
    exact hh

theorem symbol (j : ℕ) : ∃ hG : matrixCube (G x) (1/8),
    ((h.strip hₐ).pre j).ref.D = (matrixKinetic (G x) hG).D := by
  have he : h.data.G = G x := (values h.pos x h.inside).2.2
  rw [← he]
  exact ⟨h.cube,congrArg Kinetic.D ((m.rawRule W a.grid (matrixHeat Gₐ hₐ) ⌊n⌋₊).principal
    a.grid a.rolling_good.2.1.1 h.base j)⟩

#print axioms view
#print axioms symbol
end Allowed
end Critical.Shield.Prescribed
