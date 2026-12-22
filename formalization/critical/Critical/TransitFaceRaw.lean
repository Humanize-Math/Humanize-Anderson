import Critical.TransitFaceCurve
import Critical.TransitGateBounds

/-! Identify the isotropic terminal observable with the physical mean
in the chart. The mesh remains fixed as the bare mass varies. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitFaceRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}



open Seed
open scoped Classical

private theorem grid_entry {c t : ℝ} (e : Schedule c) (k : ℕ)
    (ht : 0 < t) (he : t = (e.d k)^2) {Z : Type} (V : Z → Hamiltonian) (z : Z) :
    observation e k V 0 0 z =
      (⟪zeroMode,resolved (V z + (freeCorrection 1 t zero_lt_one ht).toLinearMap.comp
        UnitTorusDomain.subtype) zeroMode⟫_ℂ).re := by
  subst t
  rw [observation,nodes,e.physical_grid]
  rfl

theorem physical_terminal (j : ℕ) (i : Cutoff) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (hr : Nonempty (Mesh s.setup (scale j) (micro (q.L+1) B i)))
    (c x : ℝ) (hc : |c-1| ≤ (q.L+1)/i.ε^2) :
    q.physicalMean φ W d B s m (q.radialChoice d B s) j i G c =
      m.terminalRead P (physical W φ m (q.L+1) B (scale j) i c x hG hn
        (q.radialChoice d B s j i hr)) := by
  let r := q.radialChoice d B s j i hr
  let a := physical W φ m (q.L+1) B (scale j) i c x hG hn r
  have he : a.finalTime = (d.s.d j)^2 := by
    rw [← Vary.final_square,MeanPath.final_radius]
    rfl
  have hk : (d.s.data j).K = a.greenScale := by rw [Course.greenScale,he]; rfl
  rw [physicalMean,dif_pos ⟨hr,hn,hG⟩,q.massExtension_eq hc,hk,Method.terminalRead]
  congr 2
  unfold Method.rawMean
  apply integral_congr_ae
  filter_upwards with z
  exact grid_entry d.s j (a.r.pos _) he (a.pre a.r.k).A z

end Critical.Trajectory.Chart
