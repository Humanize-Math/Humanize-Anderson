import Critical.AnnulusFreePick
import Critical.AnnulusFreeFrame
import Critical.AnnulusFreeBalancedSensor

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace Classical
local instance whirlFiniteFieldsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω ι : Type*} [m : MeasurableSpace Ω]
  [Fintype ι] {μ : Measure Ω}
  {l n : ℕ} [NeZero n] {r : Regions UnitTorus μ} {H : Set Ω}
  {w B c : ℝ} {x : UnitTorus}

local notation "S" => UnitTorus × UnitTorus
open Cylindrical.Channel
local notation "Grad" => (Cell n → Ω → ((Directions l) →L[ℝ] ℝ))

theorem selected_screen {tag : (S) → ι} (ht : ∀ i, MeasurableSet {x | tag x = i})
    (hH : MeasurableSet H) (h₁ : ∀ᵐ z ∂μ, z ∈ H) (hu : ∀ U, r.info U ≤ m)
    (hw : 0 < w) (F : ι → Grad) :
    Response.JointForms r x w (fun t => Response.focused μ r H x w c (F (tag t))) := by
  constructor
  · intro i
    exact selected_meas (F:=fun a => Response.focused μ r H x w c (F a) i) ht fun _ =>
      aperture_local hH (hu _)
  intro k i
  have hm : MeasurableSet[r.completed.info (closedBall (tile x i) w)] H := by
    refine ⟨univ,MeasurableSet.univ,?_⟩
    filter_upwards [h₁] with z hz
    exact propext ⟨fun _ => trivial,fun _ => hz⟩
  have hd := aperture_near (x:=x) (i:=i) (j:=i+k.val) (W:=w)
    (show i+k.val-i ∈ Set.range (Subtype.val : aperture n w → Cell n) from ⟨k,by abel⟩)
  have he : closedBall (tile x (i+k.val)) (w/4) ⊆ closedBall (tile x i) w := by
    intro z hz
    exact mem_closedBall.mpr (le_trans (dist_triangle z (tile x (i+k.val)) (tile x i))
      (by linarith only [mem_closedBall.mp hz,hd,hw]))
  refine selected_meas (mΩ:=r.completed.info (closedBall (tile x i) w)) (F:=fun a => Response.focused μ r H x w c (F a) (i+k.val))
    ht ?_
  intro a
  refine aperture_local hm ?_
  intro U hU
  exact ⟨U, r.mono he _ hU, Filter.EventuallyEq.rfl⟩

end Critical.Tangent.FreeSum
