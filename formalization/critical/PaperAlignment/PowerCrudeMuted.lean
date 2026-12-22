import PaperAlignment.PowerCrudeAllowed
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance hiddenShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance hiddenShiftMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance hiddenShiftBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open TopologicalSpace Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "cost₀" => m.cost s.grid ⌊A⌋₊ j

/-- A direction silent on the enlarged region leaves the local action of the
potential unchanged to first order, including on the fallback event. -/
theorem hidden_shift (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k)
    (x : UnitTorus) (R : ℝ) (d : H)
    (hd : ∀ b ≤ j, ∀ y, dist y x ≤ R + cost₀ → h.bareSpot π b d y = 0) :
    ∀ᵐ z ∂ν₀, ∀ f, Inside f x R → h.jointRate π j z d f = 0 := by
  let ρ (b : ℕ) := if b ≤ j then π b else 0
  have he : h.combined ρ j d = h.combined π j d := by
    funext l
    simp only [combined,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,ρ,
      if_pos (Nat.le_of_lt_succ (Fin.isLt l))]
  have hp := (h.accurate (j+1)).and (h.observed π hj)
  filter_upwards [hp,h.exact_chord (j+1) d ρ hp] with z hz ht
  obtain ⟨θ,u,ht,hu,hc,heq⟩ := ht
  have ht' := h.previous (π:=ρ) (j:=j) (d:=d) (a:=u) (z:=z) hc
  rw [he] at ht'
  have hl := h.leg hj hz.2 (fun n => (hu n).2) ht ht'
  have hm (n) : matchOn j (slotTape (u n)) (slotTape z) x (R+cost₀) := by
    intro l y hy
    rw [h.visible_tape (hu n).1,h.visible_tape hz.1,heq]
    change (h.tape (j+1) z l).val y + θ n * ((h.channels (j+1) l).lift (ρ l.val d)).val y =
      (h.tape (j+1) z l).val y
    have hh : ((h.channels (j+1) l).lift (ρ l.val d)).val y = 0 := by
      by_cases hl : l.val ≤ j
      · rw [show ρ l.val = π l.val from if_pos hl]
        exact hd l.val hl y hy
      rw [show ρ l.val = 0 from if_neg hl,ContinuousLinearMap.zero_apply,map_zero]
      rfl
    rw [hh,mul_zero,add_zero]
  intro f hf
  apply ext_inner_right ℂ
  intro g
  refine tendsto_nhds_unique (hl.slope f g) (tendsto_const_nhds.congr fun n => ?_)
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    h.match_potential (hm n) hf,sub_self,smul_zero]

theorem hidden_all [SecondCountableTopology H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) (x : UnitTorus) (R : ℝ) :
    ∀ᵐ z ∂ν₀, ∀ d : H,
      (∀ b ≤ j, ∀ y, dist y x ≤ R + cost₀ → h.bareSpot π b d y = 0) →
      ∀ f, Inside f x R → h.jointRate π j z d f = 0 := by
  let S := {d : H | ∀ b ≤ j, ∀ y, dist y x ≤ R+cost₀ → h.bareSpot π b d y = 0}
  letI : Nonempty S := ⟨⟨0,fun _ _ _ _ => by simp [bareSpot]⟩⟩
  have hh : ∀ᵐ z ∂ν₀, ∀ n : ℕ, ∀ f, Inside f x R →
      h.jointRate π j z (denseSeq S n) f = 0 := ae_all_iff.mpr fun n =>
    h.hidden_shift π hj x R _ (denseSeq S n).property
  filter_upwards [hh] with z hz d hd f hf
  let G (u : S) := h.jointRate π j z u.val f
  have hg : Continuous G :=
    ((h.jointRate π j z).continuous.comp continuous_subtype_val).clm_apply continuous_const
  have hc : IsClosed {u : S | G u = 0} := isClosed_eq hg continuous_const
  exact closure_minimal (show Set.range (denseSeq S) ⊆ {u : S | G u = 0} by
    rintro _ ⟨n,rfl⟩;exact hz n f hf) hc (denseRange_denseSeq S ⟨d,hd⟩)

end Room
end Gauge
end Critical.Shield.Method.Vary
end
