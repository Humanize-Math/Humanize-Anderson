import PaperAlignment.CommonPrescribedStrip
import Critical.RollingMeter

/-! Inside the strip the fixed mesh reproduces the actual prefix of
Prescribed.physical.  The identity holds for any choice of final mesh. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSyncFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000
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

private theorem matching {t t' n' N M : ℝ} {j : ℕ}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (m : Method q.setup)
    (r : Mesh q.setup N t) (p : Mesh q.setup M t') (hn : 0 < n) (hn' : 0 < n')
    (α : RealAxis.HeatSymbol) (d : Sample (Space Ω))
    (he : t = t') (hw : n = n') (ht : ∀ l ≤ j, r.t l = p.t l) :
    VaryMass.phase r hn (m.rawRule W r α n) d j =
      VaryMass.phase p hn' (m.rawRule W p α n') d j := by
  subst t' n'
  exact Sync.rawPhases hn α d W m ht

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

theorem sync {N : ℝ} (he : ⌊L⌋₊ = ⌊n⌋₊) (hn : 0 < (⌊h.data.i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro (2+1) B h.data.i)) :
    Sync (h.strip hₐ)
      (Prescribed.physical W φ m (2+1) B N h.data.i h.data.c
        (h.data.i.y*Real.sqrt Gₐ.det/L-1) h.cube hₐ hn r) := by
  have ht : a.startTime = micro (2+1) B h.data.i := by
    rw [Gauge.startTime,micro,micro,record_length,h.data.size.length,he]
  have hw : (⌊n⌋₊:ℝ) = ⌊h.data.i.length⌋₊ := by rw [h.data.size.length,he]
  refine ⟨rfl,ht,rfl,fun _ e => ?_⟩
  exact matching W m a.grid r a.rolling_good.2.1.1 hn
    (matrixHeat Gₐ hₐ) h.base ht hw e

#print axioms sync
end Allowed
end Critical.Shield.Prescribed
