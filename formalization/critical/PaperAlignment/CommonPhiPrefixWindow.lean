import PaperAlignment.CommonPhiPrefixArc

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPrefixWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {A Cₘ x₀ : ℝ}
open PhiPlane

/-- A fixed microscopic interval independent of the clipping parameter
and the entire bank. All insertions and all points between are included. -/
theorem prefix_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    (hH : 4 ≤ m.H) (hδ : 6*(10*q.setup.δ) ≤ 1/4)
    (hC : 0 < Cₘ) (hx : x₀ ≤ 1/4) :
    ∃ R > 0, ∀ᶠ A : ℝ in atTop, ∀ᶠ B : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ b : Bank, let m := {m with probes := b.tests}
    ∀ a : Gauge W φ m B n,
    ∀ (L c Q : ℝ) (M D : KineticMatrix) (h : FullWindow n Cₘ x₀ L c Q M D),
      let i := cutoff (a.pos.trans_le h.length.1) h.positive
      ∃ p : AnchorSite a i (center i c M) D, ∀ (j : ℕ) (hj : j ≤ a.grid.k),
        a.grid.t j ≤ R*i.ε^2 → ∀ v : a.grid.arc j,
        |(p.interior.phiPlane p.lower p.upper p.matrix).capValue hj v| < A*Q/100 := by
  obtain ⟨B₀,h₀,N₀,hbad⟩ := badSeed_tail W φ
  have hp : 0 < B₀+Cₘ := add_pos (zero_lt_one.trans_le h₀) hC
  let R := (1/4)/(B₀+Cₘ)
  have hR : 0 < R := div_pos (by norm_num) hp
  have hR' : R*(B₀+Cₘ) ≤ 1/4 := (div_mul_cancel₀ _ hp.ne').le
  refine ⟨R,hR,?_⟩
  let D₀ := φ.exists_initialNoiseTest_scale.choose
  filter_upwards [eventually_gt_atTop (100*(Cₘ+(D₀^2+Cₘ)/(10*q.setup.δ)+1))] with A hA
  filter_upwards [eventually_ge_atTop B₀] with B hB
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*Cₘ*(2*Real.pi)^2)),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*(φ.radius+3))),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop N₀),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*prefixCost q B))] with n hN hn hN₀ hprice
  intro b m' a L c Q M D h i
  have p := h.site a hβ hC hx hN
  refine ⟨p,?_⟩
  intro j hj ht v
  have hi : i.length = L := length_eq _ _
  have hu : 2*(φ.radius+3) < Real.exp i.length :=
    (hn.trans_le (h.length.1.trans_eq hi.symm)).trans_le (by linarith only [Real.add_one_le_exp i.length])
  rw [show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
    lt_div_iff₀ i.positive,mul_comm _ i.ε] at hu
  have hd := φ.exists_initialNoiseTest_scale.choose_spec.2 _ i.positive hu
  have hm : |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 := by
    unfold i
    rw [mass_unit]
    exact h.mass
  have htail := hbad i (hN₀.trans p.length) p.seed_strength
  have hr := p.prefix_arc b rfl hH hδ h₀ hB hC.le hm.le h.pair.symm hR hR' hprice htail hd hj ht v
  have hq : (coupling i.strength i.ε)^2 = Q := by
    unfold i
    rw [coupling_eq,Real.sq_sqrt h.positive.le]
  refine hr.trans_lt ?_
  change (Cₘ+(D₀^2+Cₘ)/(10*q.setup.δ)+1)*(coupling i.strength i.ε)^2 < _
  rw [hq]
  linarith only [mul_lt_mul_of_pos_right hA h.positive]

#print axioms prefix_window
end FrozenMatrix
end Critical.Shield.Prescribed
