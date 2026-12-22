import PaperAlignment.SingleWaveHeat
import PaperAlignment.SingleWaveFactor

/-! Exact identification with the paper's Fourier probes and the
screened operator at the selected face of the actual mesh. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveIdentifyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


open Waves Shield Shield.Reset Trajectory.FirstContact
open RealAxis RealAxis.HeatSymbol
variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i j : ℕ}

structure Prescribed (s : Schedule c) (j i : ℕ) : Prop where
  n : s.n = 25001
  left : s.r i = radius j i
  right : s.d i = upper j i
  z : s.z i = lowerNode j i

theorem prescribed {d : LocalPlan c} (e : d.Wave)
    (hb : d.s.b = Single.b j) (hβ : d.s.β = Single.beta j)
    (hi : d.s.ι = Single.iota j) (hn : d.s.n = 25001) :
    ∀ᶠ i in atTop, Prescribed e.scheme j i := by
  filter_upwards [e.radius,d.separated] with i h h'
  refine ⟨hn,?_,?_,?_⟩
  · rw [h,h',hb]; rfl
  · rw [e.square,Schedule.d,hβ]; rfl
  · change Real.exp (-d.s.ι*scale i) = _
    rw [hi]
    rfl

theorem Prescribed.probe_eq (h : Prescribed s j i) (u v : UnitTorusL2) :
    probe j i u v = interpolate (s.data i) u v := by
  have hh : 2*radius j i ^ 2 ≤ upper j i ^ 2 := by rw [←h.left,←h.right]; exact s.sep _
  unfold probe
  dsimp only
  rw [dif_pos hh]
  simp only [←h.left,←h.right,←h.z,←h.n]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
  {K : Space Ω → Fourier}
  (x : WaveControl r i (normalProduct (Seed.product P)) K y.b.A)
  (v : Reference y)

theorem at_face (hv : v.G = 1) (ht : y.S = (s.d i)^2) (ω : Space Ω) :
    nodes (s.data i) (s.scalar i) x.right.A 0 0 ω = v.R ω := by
  have he : v.heat = Screen.iso := by
    rw [Spatial.iso_eq]
    unfold Reference.heat
    congr 1
  have hL : v.heat.L y.s = freeCorrection 1 ((s.d i)^2) zero_lt_one
      (sq_pos_of_pos (s.hd i)) := by
    rw [← y.corr_eq,he,ht,Screen.corr_iso]
  have hR : IsDomainInverse (s.physicalOrigin i (y.b.A ω)) (v.R ω) := by
    have hh := v.inverse ω
    rw [Reference.operator,screened,hL] at hh
    exact hh
  have hz : ∃ T, IsDomainInverse (s.physicalOrigin i (y.b.A ω)) T := ⟨_,hR⟩
  rw [nodes,x.identify,s.physical_grid,resolved,dif_pos hz,hz.choose_spec.unique hR]

end Critical.Readout.WaveControl
