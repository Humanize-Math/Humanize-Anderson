import FixedMass.RareWeightedExclusions
import FixedMass.RareWeightedProbeNorm
import FixedMass.RareLinearTestWindows
import FixedMass.RareRayleighScales

/-! The finite rational tests of the linear MGF and the nonlinear
exception events use the same countably indexed compact tensors. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace FixedMass

def rareWeightedProbeIndex (k : ℕ) : RareWeightedTestIndex :=
  (Encodable.decode (α := RareWeightedTestIndex) k).getD (0,0,0,0,0)

theorem rareWeightedProbeIndex_encode (i : RareWeightedTestIndex) :
    rareWeightedProbeIndex (Encodable.encode i) = i := by
  rw [rareWeightedProbeIndex,Encodable.encodek]
  rfl

namespace RareWeightedProbeFamily

def left (d : RareWeightedProbeFamily) (i : ℕ) : C(Coordinates 4, ℝ) :=
  let v := rareWeightedProbeIndex i
  d.test v.2.1 v.2.2.2.1

def right (d : RareWeightedProbeFamily) (i : ℕ) : C(Coordinates 4, ℝ) :=
  let v := rareWeightedProbeIndex i
  d.test v.2.2.1 v.2.2.2.2

def leftLp (d : RareWeightedProbeFamily) (i : ℕ) : EuclideanRealL2 :=
  let v := rareWeightedProbeIndex i
  d.asLp v.2.1 v.2.2.2.1

def rightLp (d : RareWeightedProbeFamily) (i : ℕ) : EuclideanRealL2 :=
  let v := rareWeightedProbeIndex i
  d.asLp v.2.2.1 v.2.2.2.2

theorem compact_left (d : RareWeightedProbeFamily) (i : ℕ) :
    HasCompactSupport (d.left i : Coordinates 4 → ℝ) := d.compact _ _

theorem compact_right (d : RareWeightedProbeFamily) (i : ℕ) :
    HasCompactSupport (d.right i : Coordinates 4 → ℝ) := d.compact _ _

theorem lipschitz_left (d : RareWeightedProbeFamily) (i : ℕ) :
    ∃ B : ℝ≥0, LipschitzWith B (d.left i : Coordinates 4 → ℝ) := d.lipschitz _ _

theorem lipschitz_right (d : RareWeightedProbeFamily) (i : ℕ) :
    ∃ B : ℝ≥0, LipschitzWith B (d.right i : Coordinates 4 → ℝ) := d.lipschitz _ _

theorem coe_leftLp (d : RareWeightedProbeFamily) (i : ℕ) :
    ⇑(d.leftLp i) =ᵐ[volume] d.left i := d.coe_asLp _ _

theorem coe_rightLp (d : RareWeightedProbeFamily) (i : ℕ) :
    ⇑(d.rightLp i) =ᵐ[volume] d.right i := d.coe_asLp _ _

end RareWeightedProbeFamily

theorem eventually_compactSupport_subset_rareCenteredOpenCell
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {f : Coordinates 4 → ℝ} (hf : HasCompactSupport f) :
    ∀ᶠ n in atTop, tsupport f ⊆ rareCenteredOpenCell (L n) :=
  have ⟨D,hD⟩ := hf.exists_bound_of_continuousOn continuous_id.continuousOn
  ((tendsto_atTop.1 hL) (2*D+1)).mono fun n hn x hx i _ ↦ by
    have hx₀ : ‖x‖ ≤ D := hD x hx
    have hi : |x i| ≤ D :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx₀
    exact ⟨by linarith only [hn,neg_abs_le (x i),hi],by linarith only [hn,le_abs_self (x i),hi]⟩

namespace RareRayleighScales

def linearTime (d : RareRayleighScales) (α : ℝ) (i n : ℕ) : ℝ :=
  α*d.s (rareWeightedProbeIndex i).1 n

def linearTimeLimit (d : RareRayleighScales) (α : ℝ) (i : ℕ) : ℝ :=
  α*(d.η (rareWeightedProbeIndex i).1)^2

theorem linearTime_pos (d : RareRayleighScales) {α : ℝ} (hα : 0 < α) (i n : ℕ) :
    0 < d.linearTime α i n := mul_pos hα (d.s_pos _ _)

theorem linearTimeLimit_pos (d : RareRayleighScales) {α : ℝ} (hα : 0 < α) (i : ℕ) :
    0 < d.linearTimeLimit α i := mul_pos hα (sq_pos_of_pos (d.hη₀ _))

theorem tendsto_linearTime (d : RareRayleighScales) (α : ℝ) (i : ℕ) :
    Tendsto (d.linearTime α i) atTop (𝓝 (d.linearTimeLimit α i)) := (d.hs _).const_mul α

end RareRayleighScales
end FixedMass
