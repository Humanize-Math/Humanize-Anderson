import Critical.AnnulusFreeCoordinates
import Critical.AnnulusLeg

noncomputable section
namespace Critical.Tangent.Cylindrical.Channel
open Critical.Shield PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory FreeSum
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance whirlAlignedTape : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlAlignedCMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlAlignedCBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {n : ℕ} {a : Fin n → Channel} {x : UnitTorus}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def Travels {a : Fin n → Channel} (x : UnitTorus) (u v : Bundle a) : Prop :=
  ∀ i y, (v i).val y = (u i).val (y-x)

namespace Travels
variable {u v u' v' : Bundle a}

theorem sub (h : Travels x u v) (k : Travels x u' v') :
    Travels x (u-u') (v-v') :=
  fun i y => congrArg₂ (· - ·) (h i y) (k i y)

theorem scale (h : Travels x u v) (c : ℝ) : Travels x (c • u) (c • v) :=
  fun i y => congrArg (c * ·) (h i y)

theorem norm_le (h : Travels x u v) : ‖v‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro i
  change ‖(v i).val‖ ≤ _
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun y => ?_
  rw [h i y]
  exact ((u i).val.norm_coe_le_norm _).trans (norm_le_pi_norm u _)

theorem tends {g k : ℕ → Bundle a} (hg : Tendsto g atTop (𝓝 u))
    (h : ∀ i, Travels x (g i) (k i)) (hu : Travels x u v) :
    Tendsto k atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => ((h i).sub hu).norm_le)
    (tendsto_iff_norm_sub_tendsto_zero.mp hg)

theorem chord {g k : ℕ → Bundle a} {t : ℕ → ℝ}
    (hg : Chord t g (fun _ => u) u u') (h : ∀ i, Travels x (g i) (k i))
    (hu : Travels x u v) (hv : Travels x u' v') :
    Chord t k (fun _ => v) v v' := by
  obtain ⟨hne,hg,_,hd⟩ := hg
  exact ⟨hne,tends hg h hu,tendsto_const_nhds,
    tends hd (fun i => ((h i).sub hu).scale _) hv⟩

theorem lifted (d : Channel) {f g : RealTorusL2} (he : g = shiftNoise x f)
    (y : UnitTorus) :
    (d.lift g).val y = (d.lift f).val (y-x) := by
  change ⟪g,d.φ.test d.pos y⟫_ℝ = ⟪f,d.φ.test d.pos (y-x)⟫_ℝ
  rw [he,← shift_sample x d.φ d.pos y,LinearIsometry.inner_map_map]

theorem recorded (π : Coupling W (shiftNoise x)) (a : Fin n → Channel) :
    ∀ᵐ p ∂π.law, Travels x (record W a p.1) (record W a p.2) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [π.left.quasiMeasurePreserving.ae (read_all W a),
    π.right.quasiMeasurePreserving.ae (read_all W a),
    π.left.quasiMeasurePreserving.ae (Seed.copy_sample W (a i).φ i.val (a i).pos),
    π.right.quasiMeasurePreserving.ae (Seed.copy_sample W (a i).φ i.val (a i).pos),
    π.sample i.val (a i).φ (a i).pos] with p h₁ h₂ h₃ h₄ h₅
  intro y
  rw [h₁ i,h₂ i]
  change (((a i).φ.sample (Seed.copy W i.val) (a i).ε p.2) y).re =
    (((a i).φ.sample (Seed.copy W i.val) (a i).ε p.1) (y-x)).re
  rw [h₃,h₄,Function.comp_apply,Function.comp_apply,h₅]
  rfl

end Travels
end Critical.Tangent.Cylindrical.Channel
