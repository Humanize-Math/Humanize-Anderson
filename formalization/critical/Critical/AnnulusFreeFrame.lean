import Critical.AnnulusFreeBeams
import Critical.AnnulusFreePlate

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace Classical
local instance whirlShieldFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 210000

variable {l n : ℕ} [NeZero n] {W : ℝ} {x : UnitTorus}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

namespace Response
local notation "tags₀" => (Subtype.val : aperture n W → Cell n)

structure Screened (b : Response μ n (Directions l)) (r : Regions UnitTorus μ) (H : Set Ω)
    (x : UnitTorus) (W : ℝ) : Prop where
  measured : MeasurableSet H
  full : ∀ᵐ z ∂μ, z ∈ H
  sub : ∀ U, r.info U ≤ m
  width : 0 < W
  unit : ∀ i j, Supported (b.basis i j) (closedBall (tile x i) (W/4))
  extent : ∀ z ∈ H, ∀ i j, Supported (b.primitive i z j) (closedBall (tile x i) (W/4))
  strong : ∀ i, StronglyMeasurable (b.primitive i)
  localValue : ∀ i, StronglyMeasurable[r.completed.info (closedBall (tile x i) W)] (b.primitive i)

def focused (μ : Measure Ω) (r : Regions UnitTorus μ) (H : Set Ω)
    (x : UnitTorus) (W c : ℝ) (F : (Cell n → Ω → (Directions l) →L[ℝ] ℝ)) : (Cell n → Ω → (Directions l) →L[ℝ] ℝ) :=
  fun i => apertureField μ r H (tile x i) (W/4) c (F i)

variable {r : Regions UnitTorus μ} {H : Set Ω} {c : ℝ} {F : (Cell n → Ω → (Directions l) →L[ℝ] ℝ)}
    {b : Response μ n (Directions l)} (p : b.Screened r H x W)
local notation "G" => focused μ r H x W c F

include p

theorem Screened.ambient (i : Cell n) : StronglyMeasurable (G i) :=
  aperture_local p.measured (p.sub _)

theorem Screened.near (a : aperture n W) (i : Cell n) :
    StronglyMeasurable[r.completed.info (closedBall (tile x i) W)] (G (i+a.val)) := by
  have hm : MeasurableSet[r.completed.info (closedBall (tile x i) W)] H := by
    refine ⟨univ,MeasurableSet.univ,?_⟩
    filter_upwards [p.full] with z hz
    exact propext ⟨fun _ => trivial,fun _ => hz⟩
  have hw := p.width
  have hd := aperture_near (x:=x) (i:=i) (j:=i+a.val) (W:=W)
    (show i+a.val-i ∈ Set.range tags₀ from ⟨a,by abel⟩)
  have he : closedBall (tile x (i+a.val)) (W/4) ⊆ closedBall (tile x i) W := by
    intro z hz
    exact mem_closedBall.mpr (le_trans (dist_triangle z (tile x (i+a.val)) (tile x i))
      (by linarith only [mem_closedBall.mp hz,hd,hw]))
  refine aperture_local hm ?_
  intro S hs
  exact ⟨S, r.mono he _ hs, Filter.EventuallyEq.rfl⟩

theorem Screened.off (z : Ω) (i j : Cell n) (h : j-i ∉ Set.range tags₀) :
    G j z (b.basis i) = 0 ∧ G j z (b.primitive i z) = 0 := by
  have hd := aperture_far (W:=W) (x:=x) (i:=i) (j:=j) h
  exact ⟨aperture_zero fun _ => beams_zero hd (p.unit i),
    aperture_zero fun hz => beams_zero hd (p.extent z hz i)⟩

omit p

variable {N θ C K g : ℝ}
local notation "w₁" => C*Real.log N/n
local notation "map₁" => (Subtype.val : aperture n (w₁) → Cell n)
local notation "X₁" => focused μ r H x (w₁) (K*g) F

def Screened.base (v : b.Screened r H x (w₁))
    (hf : b.D = X₁) (hk : 0 ≤ K) (hg : 0 < g)
    (hq : colours (depth N C)^2 ≤ allowance N θ)
    (hw : (w₁) ≤ (depth N C:ℝ)/n) :
    b.Base r.completed x N θ C g K map₁ := by
  refine ⟨⟨Subtype.val_injective,?_,?_⟩,
    (aperture_card hw).trans hq,fun a => a.property.trans (half_le_self v.width.le),hg,
    ?_,?_,?_,?_,?_⟩
  · intro i j h
    rw [hf]
    exact Filter.Eventually.of_forall fun z => (v.off z i j h).1
  · intro i j h
    rw [hf]
    exact Filter.Eventually.of_forall fun z => (v.off z i j h).2
  · intro i
    rw [hf]
    exact Filter.Eventually.of_forall fun z => aperture_bound (mul_nonneg hk hg.le) z
  · intro a i
    unfold gain
    rw [hf]
    exact beam_link (v.ambient _) stronglyMeasurable_const
  · intro a i
    unfold coupling
    rw [hf]
    exact beam_link (v.ambient _) (v.strong i)
  · intro a i
    unfold gain
    rw [hf]
    exact beam_link (m:=r.completed.info (closedBall (tile x i) (w₁))) (v.near a i) stronglyMeasurable_const
  · intro a i
    unfold coupling
    rw [hf]
    exact beam_link (m:=r.completed.info (closedBall (tile x i) (w₁))) (v.near a i) (v.localValue i)

theorem Screened.sensor (v : b.Screened r H x (w₁))
    (d₁ : b.Base r.completed x N θ C g K map₁) (hk : 0 ≤ K) :
    Sensing d₁ X₁ :=
  ⟨v.off,fun _ => Filter.Eventually.of_forall fun z => aperture_bound (mul_nonneg hk d₁.positive.le) z,
    fun _ _ => beam_link (v.ambient _) stronglyMeasurable_const,
    fun _ i => beam_link (v.ambient _) (v.strong i),
    fun a i => beam_link (m:=r.completed.info (closedBall (tile x i) (w₁))) (v.near a i) stronglyMeasurable_const,
    fun a i => beam_link (m:=r.completed.info (closedBall (tile x i) (w₁))) (v.near a i) (v.localValue i)⟩

end Response
end Critical.Tangent.FreeSum
