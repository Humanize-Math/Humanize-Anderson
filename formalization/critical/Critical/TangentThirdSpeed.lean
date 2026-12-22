import Critical.TangentThirdCombo

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SpeedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


theorem Network.lower (h : Network P S p L κ) (hρ : 0 < ρ) :
    Network P S p L ρ :=
  ⟨h.pos,h.small,hρ,h.separate⟩

theorem Network.long (h : Network P S p L κ) : 0 ≤ L := by
  obtain ⟨d,hd,hl,-⟩ := h.separate
  exact le_trans (by positivity) hl

theorem Grouped.slow (h : Grouped P S p X A L κ) (hh : Network P S p L κ)
    (hk : ρ ≤ κ) : Grouped P S p X A L ρ := by
  obtain ⟨U,hu,hv⟩ := h.cells
  refine ⟨h.positive,U,hu,fun i j => ⟨(hv i j).moment,fun R hr => ?_⟩⟩
  have hw := hh.pos
  have hh' : 0 ≤ R := by linarith only [mul_nonneg hh.long hw.le,hr]
  have he : Real.exp (-(κ/4)*(R/w)) ≤ Real.exp (-(ρ/4)*(R/w)) := by gcongr
  have hc := (hv i j).apart R hr
  have h₀ := hc.cost.le
  refine ⟨hc.cost,hc.moment,fun hx => (hc.far hx).weaken
    (mul_le_mul_of_nonneg_left he h₀),fun hx => ?_⟩
  obtain ⟨F,hF,hg⟩ := hc.patch hx
  exact ⟨F,hF,hg.weaken (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le he 2) h₀)⟩

theorem Network.basic {Q U V : Ω → ℂ}
    (h : Network P S p L κ) (hx : Witnesses P S p X F Q A L κ)
    (hy : Witnesses P S p Y G U A L κ) (hz : Witnesses P S p Z J V A L κ)
    (h₀ : τ₃ μ F G J = 0) : ‖τ₃ μ X Y Z‖ ≤ 3*tree L κ*A^4*w^2 := by
  have he : τ₃ μ X Y Z = τ₃ μ (X-F) Y Z + τ₃ μ F (Y-G) Z + τ₃ μ F G (Z-J) := by
    rw [hx.full.finite.triple_sub hx.first.finite hy.full.finite hz.full.finite,
      hy.full.finite.triple_mid hy.first.finite hx.first.finite hz.full.finite,
      hz.full.finite.triple_end hz.first.finite hx.first.finite hy.first.finite,h₀]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (h.three hx.extra hy.full hz.full)
      (h.three hx.first hy.extra hz.full)))
    (h.three hx.first hy.first hz.extra)).trans_eq (by ring))

theorem Network.cumulant (h : Network P S p L κ) (hv : Wipe P S p U V K A L κ)
    (ho : Odd P V V) (a b c d r u : I) :
    ‖τ₃ μ (note U a b) (note U c d) (note U r u)‖ ≤ 3*tree L κ*A^4*w^2 := by
  obtain ⟨x,hx⟩ := hv a b
  obtain ⟨y,hy⟩ := hv c d
  obtain ⟨z,hz⟩ := hv r u
  have hh := h.basic hx hy hz (ho a b c d r u)
  rw [(hv.finite a b).constant_change hy.full.finite hz.full.finite,
    (hv.finite a b).both (hv.finite c d) (hv.finite r u)] at hh
  exact hh

theorem Network.second (h : Network P S p L κ) (hv : Wipe P S p U V K A L κ)
    (hx : Grouped P S p X B L ρ) (hr : 0 < ρ) (hh : ρ ≤ κ) (a b c d : I) :
    ‖τ₃ μ X (note U a b) (note U c d)‖ ≤ tree L ρ*(B*A*A)*w^2 := by
  obtain ⟨y,hy⟩ := hv a b
  obtain ⟨z,hz⟩ := hv c d
  have hu := (h.lower hr).three hx (hy.full.slow h hh) (hz.full.slow h hh)
  rwa [hx.finite.both (hv.finite a b) (hv.finite c d)] at hu

end Residual
end Critical.Trajectory.FirstContact.Outer
