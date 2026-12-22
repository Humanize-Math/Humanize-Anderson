import Critical.AnnulusFreeExponential
import Critical.AnnulusFreeTwinShell
import Critical.AnnulusFreeTwinBeam

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace Classical
local instance whirlNearbyCircleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 450000
variable {Ω : Type*} {l n L : ℕ} [NeZero n] {W : ℝ} {x : UnitTorus}
local notation "D₁" => Directions l

def circle (W : ℝ) (j : Cell n) : Finset (Cell n) :=
  Finset.univ.image fun a : aperture n W => j-a.val

theorem circle_card {b : ℕ} (hw : W ≤ (b:ℝ)/n) (j : Cell n) :
    ((circle W j).card:ℝ) ≤ colours b^2 := by
  refine le_trans ?_ (aperture_card hw)
  exact_mod_cast (Finset.card_image_le.trans_eq Finset.card_univ)

private theorem full_beam {i j : Cell n} {u : Directions l}
    (hi : i ∉ circle W j) (hw : 0 ≤ W)
    (hu : ∀ a, Supported (u a) (closedBall (tile x i) (W/16))) :
    beams l (tile x j) (W/4) u = 0 := by
  have he : j-i ∉ Set.range (Subtype.val : aperture n W → Cell n) := by
    rintro ⟨a,ha⟩
    exact hi (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by rw [ha]; abel⟩)
  apply beams_zero (aperture_far (x:=x) he)
  intro k
  filter_upwards [hu k] with y hy
  intro hn
  exact hy (fun hm => hn (Metric.closedBall_subset_closedBall (by linarith : W/16 ≤ W/4) hm))

theorem whirl_circle (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → Directions l) (P : Cell n → Ω → Directions l)
    (d₀ : ℝ) (z : Ω) (j : Cell n) (hw : 0 ≤ W)
    (ht : ∀ i, ‖h i‖ ≤ 1)
    (hh : ∀ i a, Supported (h i a) (closedBall (tile x i) (W/16)))
    (hp : ∀ i a, Supported (P i z a) (closedBall (tile x i) (W/16))) :
    ‖beams l (tile x j) (W/4) (whirl hm Y Z h P d₀ z)‖ ≤
      localEnvelope hm Y Z P (circle W j) d₀ z :=
  whirl_norm hm Y Z h P d₀ z (beam_norm _ _ _) ht fun i hi =>
    ⟨full_beam hi hw (hh i),full_beam hi hw (hp i)⟩

def sector (x : UnitTorus) (j : Cell n) (N g κ : ℝ) (i : Cell n) :=
  g/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j)

theorem sector_total {κ g N : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hn : 1 ≤ N)
    (hs : decayPrice (div_pos hκ (by norm_num : (0:ℝ)<128)) ≤ N)
    (x : UnitTorus) (j : Cell n) :
    (∑ i, sector x j N g κ i) ≤ g/N^10 := by
  have hn' := zero_lt_one.trans_le hn
  unfold sector
  rw [←Finset.mul_sum]
  have he (i : Cell n) : FreeSum.separation x i j = FreeSum.separation x j i := by
    unfold FreeSum.separation
    rw [dist_comm]
  simp_rw [he]
  refine (mul_le_mul_of_nonneg_left ((separated_sum (show 0 < κ/128 by positivity) x j).trans hs)
    (by positivity : 0 ≤ g/N^11)).trans_eq ?_
  field_simp
  ring

end Critical.Tangent.FreeSum
