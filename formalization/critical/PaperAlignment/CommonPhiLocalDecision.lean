import PaperAlignment.CommonPhiLocalEnergy
import PaperAlignment.CommonPhiPrefixPhase

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalDecisionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

open LocalSeed
variable {j : ℕ} {D T : ℝ}

/-- The score and the low-energy detector are simultaneously silent
if the relevant testing balls see only small bare fluctuations. The
positive corrections on earlier layers need no smallness assumption. -/
theorem local_decision (hg : ∀ l k, M' l k = M' k l)
    (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H) (hδ : 6*(10*q.setup.δ) ≤ 1/4)
    (hD : 0 ≤ D) (hB : D ≤ B) (hC : |c-1| ≤ D/i.ε^2)
    (hT : T*(D+D) ≤ 1/4) (ht : a.grid.t (j+1) ≤ T*i.ε^2)
    (z : ℕ → Ω) (y : UnitTorus)
    (hy : ∀ x ∈ testing (m.width.B*Real.sqrt (a.grid.t (j+1))) y ∪
        testing (m.C*(⌊n⌋₊:ℝ)*Real.sqrt (a.grid.t (j+1))) y,
      |coupling i.strength i.ε * (φ.sample (Seed.copy W 0) i.ε z x).re| ≤ D/i.ε^2) :
    ((η₀).node j).F (restore W z) y = 0 := by
  let t := a.grid.t (j+1)
  let Y := φ.sample (Seed.copy W 0) i.ε z
  let X := -initialEffectivePotential D i.strength i.ε (c-1) Y
  let S := testing (m.width.B*Real.sqrt t) y ∪ testing (m.C*(⌊n⌋₊:ℝ)*Real.sqrt t) y
  have hp := sq_pos_of_pos i.positive
  have ht' := a.grid.pos (j+1)
  have he : t*‖X‖ ≤ 1/4 := by
    have hh : ‖X‖ ≤ D/i.ε^2 + |c-1| := by
      unfold X
      rw [norm_neg]
      exact initialEffectivePotential_norm_le hD _ _ _
    refine (mul_le_mul ht (hh.trans (add_le_add le_rfl hC)) (norm_nonneg _) (ht'.le.trans ht)).trans ?_
    rw [←add_div,mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact hT
  let r := (η₀)
  let α := matrixHeat Gₐ u.matrix
  have hl (A : Set UnitTorus) (hA : A ⊆ S) :
      CoerciveOn α ((r.stage j).A (restore W z)) t (1/4) A := by
    refine local_gap ht' (r.stage j) (restore W z) (r.principal_layer (restore W z) j) u.matrix he ?_
    intro v hv
    refine le_trans ?_ (r.price_ge_start (restore W z) j v)
    unfold r
    rw [u.prefix_value hg,restore_field,Micro.price,Micro.price,ContinuousLinearMap.neg_apply]
    rw [ContinuousLinearMap.neg_apply,local_operator i (φ.sample (Seed.copy W 0) i.ε z) (c-1) hB
      (fun x hx => hy x (hA hx)) v hv]
  have hw : 0 < m.width.B := lt_of_lt_of_le (by norm_num) m.width.wide
  change ((m.probes (Real.sqrt t)).choice (r.stage j) α ht' (m.width.B*Real.sqrt t)
    (m.C*(⌊n⌋₊:ℝ)*Real.sqrt t) m.H (10*q.setup.δ)).F (restore W z) y = 0
  rw [hb]
  exact LocalSeed.silent b ht' (mul_pos (by norm_num) q.setup.pos) hδ hH
    (mul_pos hw (Real.sqrt_pos.mpr ht')) (hl _ subset_union_left) (hl _ subset_union_right)

end AnchorSite
end Critical.Shield.Prescribed
