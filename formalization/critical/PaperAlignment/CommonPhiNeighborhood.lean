import PaperAlignment.CommonPhiStrict

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiNeighborhoodFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-! Parameter neighborhoods here allow independent changes of mass,
coupling, kinetic matrix and logarithmic cutoff at fixed reference. -/
namespace Interior

theorem phi_neighborhood (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
    (hₐ : matrixCube Gₐ (1/8)) : ∀ᶠ u in 𝓝 (input L x), PhiPlane a hₐ u := by
  let U := input L x
  have he : -U.1 = L := neg_neg _
  have hx : U.2.1 = x := rfl
  have hL : Continuous (fun u : Input => -u.1) := by fun_prop
  have hv : Continuous (fun u : Input => u.2.1.2.1 * Real.sqrt (-u.1)) := by fun_prop
  have hm : Continuous (fun u : Input => |u.2.1.1| - 2*Real.exp (2*(-u.1))) := by fun_prop
  have hk : Continuous (fun u : Input => ‖kinetic u.2.1‖) := by fun_prop
  have hc : Continuous (fun u : Input =>
      a.startTime * (|u.2.1.1 - 1| + B*Real.exp (2*(-u.1)))) := by fun_prop
  have h₁ : ∀ᶠ u in 𝓝 U, -u.1 ∈ Ioo (1:ℝ) (n+2) :=
    (hL.tendsto U).eventually (isOpen_Ioo.mem_nhds (by rw [he]; exact ⟨hl,hu⟩))
  have h₂ : ∀ᶠ u in 𝓝 U, u.2.1.2.1 * Real.sqrt (-u.1) ∈ Ioo Real.pi (2*Real.pi) :=
    (hv.tendsto U).eventually (isOpen_Ioo.mem_nhds (by rw [he,hx]; exact h.strength))
  filter_upwards [h₁,h₂,(hm.tendsto U).eventually (gt_mem_nhds (by
    simp only [hx,he]; exact sub_neg.mpr h.mass : |U.2.1.1| - 2*Real.exp (2*(-U.1)) < 0)),
    (hk.tendsto U).eventually (gt_mem_nhds (by rw [hx]; exact h.principal :
      ‖kinetic U.2.1‖ < 1/16)),(hc.tendsto U).eventually (gt_mem_nhds (by
      rw [he,hx]; exact h.clip : a.startTime * (|U.2.1.1-1| + B*Real.exp (2*(-U.1))) < 1/8))]
      with u h₁ h₂ h₃ h₄ h₅
  have hs : ‖kinetic u.2.1‖ < 1/16 := h₄
  exact ⟨⟨h₁.1.le,h₁.2.le,zero_lt_one.trans h₁.1,
    ⟨⟨h₂.1.le,h₂.2.le⟩,(sub_neg.mp h₃).le,hs.le.trans (by norm_num)⟩,hs.le,h₅.le⟩⟩

end Interior
end Critical.Shield.Prescribed
