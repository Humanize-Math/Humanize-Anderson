import PaperAlignment.SingleRecordRead
import PaperAlignment.CommonSiteWindow
import PaperAlignment.CommonShiftNorm
import Critical.AlarmAlignBody

/-! Part II, §19. The isotropic readout at the physical stopping radius
has variance O(1/N) whenever its matched entry has this estimate and the
smoothed entries are on the natural moment scale. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance singleRecordBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
variable {L c w : ℝ}

theorem matrix_window (hb : 0 < β) :
    ∀ᶠ N : ℝ in atTop,
      let d := 2*(⌊N⌋₊:ℝ)^(-(1/2:ℝ))
      0 ≤ d ∧ d ≤ β/256 ∧ d ≤ 1 ∧ 1/Real.sqrt N ≤ d := by
  filter_upwards [Gauge.site_window hb (show (0:ℝ) < 1/2 by norm_num) 1 0,
    eventually_ge_atTop (1:ℝ)] with N h hN d
  obtain ⟨hd,hb',hs⟩ := h (A:=N) rfl le_rfl
  refine ⟨hd,hb',by unfold d; linarith only [hs],?_⟩
  have hn : (0:ℝ) < ⌊N⌋₊ := by
    exact_mod_cast (Nat.floor_pos.mpr hN)
  rw [Real.sqrt_eq_rpow,one_div,←Real.rpow_neg (zero_le_one.trans hN)]
  exact (Real.rpow_le_rpow_of_nonpos hn (Nat.floor_le (zero_le_one.trans hN))
    (by norm_num : -(1/2:ℝ) ≤ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem record_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hprof : m.Profiles)
    (D : ℝ) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := recordContact W φ m p r h ht hp hd u
      let t := -u.s
      ∀ {x : Trajectory.Body}, G x = p.G → matrixCube p.G (1/Real.sqrt N) →
      Arc.Entries (supply P) 2 (peeling t) (Real.exp t) y.field (D*Arc.Scale.price N 2) →
      ∀ {c : ℝ} (s : Readout.Schedule c) (j : ℕ), y.S = (s.d j)^2 →
      let Z := terminalEntry s j y.b.A
      MemLp Z 2 (supply P) ∧ ProbabilityTheory.variance Z (supply P) ≤
        (3/2)*ProbabilityTheory.variance (Alarm.Kernel.constant y.field) (supply P) + 3*(1/(48*N)) := by
  obtain ⟨C,E,γ,hC,hE,hγ,h⟩ := record_power W φ m L B hprof
  filter_upwards [h,matrix_window q.beta,power_rate (show (0:ℝ) < 1/2 by norm_num) hγ hC hE D]
    with N hm hw hr
  intro p r h ht hp hd u y t x hx hG hE c s j hs Z
  obtain ⟨hd₀,hδ,hd₁,hδ'⟩ := hw
  have hc : ‖kinetic x‖ ≤ 1/8 := norm_kinetic (by norm_num)
    (by rw [hx]; exact matrixCube_of_upper p.symm p.cube)
  have he : y.a = matrixHeat (G x) (cube x hc) := by
    change matrixHeat p.G (matrixCube_of_upper p.symm p.cube) = matrixHeat (G x) _
    congr 1
    exact hx.symm
  let v : Reference y := ⟨G x,cube x hc,G x,cube x hc,he,
    fun i j => by rw [sub_self,abs_zero]; exact hd₀.trans hδ⟩
  have hh (i j) : |G x i j - (1:KineticMatrix) i j| ≤ 2*(⌊N⌋₊:ℝ)^(-(1/2:ℝ)) := by
    rw [hx]
    exact (hG i j).trans hδ'
  let z : Reference y := ⟨1,Spatial.identityCube,G x,cube x hc,he,fun i j => (hh i j).trans hδ⟩
  have ha : y.a.ω = matrixSymbol (G x) := by rw [he]; rfl
  obtain ⟨T,hT,hb⟩ := hr (Nat.lt_floor_add_one N)
  have hv := (hm p r h ht hp hd u hc ha z v rfl hd₀ hd₁ hh hT hE).trans hb
  have hz := measure_lp P z hc ha
  have h₀ := measure_lp P v hc ha
  have h₁ := (variance_lower_perturbation hz h₀).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3)))
  rw [measure_original v hc ha he.symm,←measure_isotropic z rfl s j hs] at h₁
  rw [←measure_isotropic z rfl s j hs] at hz
  exact ⟨hz,h₁⟩

end Comparison
end Critical.Shield.Reset
