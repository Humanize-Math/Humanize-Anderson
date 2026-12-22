import PaperAlignment.CommonPrescribedSync

/-! Inside the strip the fixed mesh reproduces the actual prefix of
Prescribed.physical.  The identity holds for any choice of final mesh. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 70000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)
open Method.MeanPath Alarm

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

private theorem times {b b' : Course (Space Ω) m}
    (d : Sync b b') (h : b'.r.t = b.r.t) : b'.pre = b.pre :=
  funext fun j => (d.phase j (fun i _ => congrFun h.symm i)).symm

private theorem refit {t t' N : ℝ} (r : Mesh q.setup N t) (ht : t = t') :
    ∃ r' : Mesh q.setup N t', r'.t = r.t := by
  subst t'
  exact ⟨r,rfl⟩

theorem actual (he : ⌊L⌋₊ = ⌊n⌋₊) :
    ∃ (hn : 0 < (⌊h.data.i.length⌋₊:ℝ)) (r : Mesh q.setup n (micro (2+1) B h.data.i)),
      let p := Prescribed.physical W φ m (2+1) B n h.data.i h.data.c
        (h.data.i.y*Real.sqrt Gₐ.det/L-1) h.cube hₐ hn r
      p.a = matrixHeat Gₐ hₐ ∧ p.r.t = a.grid.t ∧ p.pre = (h.strip hₐ).pre := by
  have ht : a.startTime = micro (2+1) B h.data.i := by
    rw [Gauge.startTime,micro,micro,record_length,h.data.size.length,he]
  have hn : 0 < (⌊h.data.i.length⌋₊:ℝ) := by
    rw [h.data.size.length,he]
    exact a.rolling_good.2.1.1
  obtain ⟨r,hr⟩ := refit a.grid ht
  have hh := h.sync hₐ he hn r
  refine ⟨hn,r,hh.symbol.symm,hr,?_⟩
  exact times hh hr

#print axioms actual
end Allowed
end Critical.Shield.Prescribed
