import PaperAlignment.WorkingRegion
import Critical.StripAlong

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

open Alarm Method
open scoped FixedMass
local instance workingSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {B : ℝ} {a : Plan β} {m : Method a.setup}
  {x : Trajectory.Body}

namespace Region

theorem principal (h : Region β J L x) (hL : 0 < L) :
    Seed.Principal (record hL x).kinetic := by
  apply Seed.recorded_principal
  rw [(values hL x h.toInside).2.2]
  exact fun i j => (h.cube i j).trans (by norm_num)

variable (s : Gauge W φ m B L)

theorem origin (h : Region β J L x) : (s.sample x).Origin W φ (2+1) B := by
  let p := record s.pos x
  have he : |p.i.y*Real.sqrt p.G.det/p.i.length-1| ≤ 2*β/1000 := by
    unfold p
    rw [record_length,(values s.pos _ h.toInside).2.2,clock_eq _ _ h.toInside]
    exact h.close
  exact ⟨L,p.i,p.c,_,p.G,matrixCube_of_upper p.symm p.cube,
    (s.start x).good.2.1.1,s.mesh x,s.fits_at x,s.start x,h.principal s.pos,
    point_mass p.size.length p.mass,he,rfl⟩

theorem data (h : Region β J L x) :
    (s.sample x).i.length = L ∧ (s.sample x).i.ε = Real.exp (-L) ∧
    (s.sample x).i.variance = x.2.1^2 ∧
    (s.sample x).x = clock x/L - 1 ∧
    (s.sample x).a = matrixHeat (G x) (small_cube h.cube) := by
  obtain ⟨_,hg,hG⟩ := values s.pos x h.toInside
  refine ⟨s.at_length _,record_scale s.pos _,?_,?_,?_⟩
  · exact congrArg (fun r : ℝ => r^2) hg
  · change (record s.pos x).i.y*Real.sqrt (record s.pos x).G.det /
      (record s.pos x).i.length - 1 = _
    rw [record_length,hG,clock_eq _ _ h.toInside]
    rfl
  · change matrixHeat _ (matrixCube_of_upper (record s.pos x).symm (record s.pos x).cube) = _
    have hm : ∀ {U V : KineticMatrix} (hu : matrixCube U (1/8)) (hv : matrixCube V (1/8)),
      U = V → matrixHeat U hu = matrixHeat V hv := by
      intro U V _ _ he
      subst V
      rfl
    exact hm _ _ hG

theorem at_body (h : Region β J L x) :
    Along.At W φ m s.grid (record s.pos x) (s.sample x) :=
  at_from_inputs (m := m) (record s.pos 0).i s.grid (record s.pos x) (s.mesh x) (s.start x)
    ((record_scale s.pos x).trans (record_scale s.pos 0).symm) (s.mesh_eq x).1 (s.mesh_eq x).2
    (s.fits_at x) (h.principal s.pos) s.step

theorem along {D : Set ℝ} {f : ℝ → Trajectory.Body} (hc : ContinuousOn f D)
    (hs : ∀ z ∈ D, Region β J L (f z)) :
    Along W φ a m 2 B (s.sample ∘ f) D := by
  obtain ⟨h₁,h₂,h₃⟩ := moving s.pos hc (fun z hz => (hs z hz).toInside)
  exact along_from_at (record s.pos 0).i s.grid (fun z => record s.pos (f z))
    (s.sample ∘ f) h₁ h₂ h₃ (fun z hz => (hs z hz).at_body s)

end Region

end Working
end Critical.Shield.Prescribed
