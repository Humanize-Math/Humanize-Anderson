import PaperAlignment.CommonPhiPointWindow
import PaperAlignment.CommonPhiScatterField

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Every capped point in the native closed strip is in the domain of
the monitor. This version does not require the user to provide chart
admissibility or a decoded cutoff. -/
theorem point_bundle (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (l : Direct.List) {A x₀ : ℝ} (hA : 0 < A) (hx' : x₀ ≤ 1/3)
    (hm : Delayed.VarianceLimit W φ m A x₀ Cₘ J hB d₀)
    (hv : Delayed.RadiusVariationLimit W φ m A x₀ Cₘ l hB d₀) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    ∀ (L c Q : ℝ) (M D : KineticMatrix) (h : Window n Cₘ x₀ L c Q M D),
      let hL := a.pos.trans_le h.length.1
      let i := cutoff hL h.positive
      AnchorSite a i (center i c M) D ∧
      chart L c Q M D ∈ MovingCap.admissible a ∧
      (Cap a A hL h.positive c M D →
       chart L c Q M D ∈ MovingCap.physical a A x₀ ∧
       (MeasuredExpansion a hβ θ C i c D M →
         chart L c Q M D ∈ MovingCap.viable a C θ E d ∧
         PointTest (terminal_spec a hβ).1 (terminal_spec a hβ).2 θ C E d L c Q M D)) := by
  have h₀ := (((hm.walk hA.le).band hA.le hₘ.le hJ).high hA.le).radius hA.le
  have hM := (h₀.zero hA.le hₘ.le hJ).modes
  have hV := hv.costly hₘ.le hJ hδ
  have hL := (hM.costly_spectral (zero_le_one.trans hJ) hV).lift hA.le
  filter_upwards [phi_costly_direction W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ
    (α:=1) zero_lt_one l hx' (hL.observations hJ hδ)] with C hC
  filter_upwards [hC] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB',tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*Cₘ*(2*Real.pi)^2))] with n hn hN
  intro a L c Q M D h hp i
  have p := h.site a hβ hₘ hx' hN
  have he := (p.coordinates_physical h.pair.reference h.pair.symmetric rfl 1 1).1
  rw [chart_eq] at he
  refine ⟨p,he,?_⟩
  intro hh
  obtain ⟨_,hph,hsite⟩ := h.data hp p hh
  refine ⟨hph,?_⟩
  intro hme
  obtain ⟨p',_,_,_,hd⟩ := hn a i c D M hsite
  have hx : |i.y * Real.sqrt D.det / i.length-1| ≤ 1/4 := by
    unfold i
    rw [clock_eq,clock_offset]
    exact h.clock.trans (by linarith only [hx'])
  exact ⟨⟨i,center i c M,D,p',h.pair.symmetric,hx,(chart_eq hp h.positive c M D).symm,hd hme⟩,
    point_of_direction hp h.positive p' h.pair.reference h.pair.symmetric (hd hme)⟩

end FrozenMatrix
end Critical.Shield.Prescribed
