import Critical.AnnulusFreeCells
import Critical.SeedVolume

/-! Exact averaged tiling without a measurable choice of half-open
cells. Both endpoint variables are integrated in the physical torus. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass
local instance whirlTileFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlTileVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 370000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)

def patch (t ℓ : ℝ) (x : UnitTorus) : Set (UnitTorus × UnitTorus) :=
  {u | dist u.1 x < t/2 ∧ dist u.1 u.2 ≤ ℓ*t}

def core (t ℓ : ℝ) : Set (UnitTorus × UnitTorus) :=
  {u | dist u.1 u.2 ≤ ℓ*t}

theorem patch_meas (t ℓ : ℝ) (x : UnitTorus) : MeasurableSet (patch t ℓ x) :=
  (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x))) measurable_const).inter
    (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

theorem core_meas (t ℓ : ℝ) : MeasurableSet (core t ℓ) :=
  measurableSet_le (measurable_fst.dist measurable_snd) measurable_const

variable {n : ℕ} [NeZero n]

theorem coord_far (i : Fin n) (hi : i ≠ 0) :
    1/(n:ℝ) ≤ ‖((i.val/(n:ℝ):ℝ) : AddCircle (1:ℝ))‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ha : 1/(n:ℝ) ≤ i.val/(n:ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact_mod_cast (show 1 ≤ i.val by
      have hh : i.val ≠ 0 := fun h => hi (Fin.ext h)
      omega)
  have hb : i.val/(n:ℝ) ≤ 1 - 1/(n:ℝ) := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hn,one_mul]
    exact_mod_cast i.isLt
  have hz : 0 < 1/(n:ℝ) := by positivity
  by_cases hh : i.val/(n:ℝ) ≤ 1/2
  · have hs := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero (x:=i.val/(n:ℝ))).mpr
      (by rw [abs_of_pos (hz.trans_le ha),abs_one]; exact hh)
    rw [hs,abs_of_pos (hz.trans_le ha)]
    exact ha
  have hs := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero (x:=i.val/(n:ℝ)-1)).mpr
    (by rw [abs_one,abs_of_neg (by linarith)]; linarith)
  rw [AddCircle.coe_sub,AddCircle.coe_period (1:ℝ),sub_zero,abs_of_neg (by linarith)] at hs
  rw [hs]
  linarith

theorem tile_far (x : α) (i j : Cell n) (h : i ≠ j) :
    1/(n:ℝ) ≤ dist (tile x i) (tile x j) := by
  let d := i-j
  have he : d ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨k,hk⟩ : ∃ k, d k ≠ 0 := not_forall.mp (fun h => he (funext h))
  have hi : i = j+d := by unfold d; abel
  rw [hi,tile,tile,grid_add,← add_assoc,dist_comm]
  refine le_trans ?_ (dist_le_pi_dist _ _ k)
  simp only [Pi.add_apply,dist_self_add_right]
  exact coord_far (d k) hk

theorem cells_ae (x : α) :
    ∀ᵐ y ∂σ, ∃ i : Cell n, y ∈ ball (tile x i) ((1/(n:ℝ))/2) := by
  let S (i : Cell n) := ball (tile x i) ((1/(n:ℝ))/2)
  have hd : ((Finset.univ : Finset (Cell n)) : Set (Cell n)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact ball_disjoint_ball ((le_of_eq (add_halves _)).trans (tile_far x i j hij))
  have hm : MeasurableSet (⋃ i ∈ (Finset.univ : Finset (Cell n)), S i) :=
    Finset.measurableSet_biUnion _ (fun i _ => measurableSet_ball)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have he : (σ).real (⋃ i ∈ (Finset.univ : Finset (Cell n)), S i) = 1 := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    have hb : 1/(n:ℝ)/2 ≤ 1/2 := div_le_div_of_nonneg_right
      (div_le_self zero_le_one hu) (by norm_num)
    simp only [S,Seed.ball_small _ (by positivity) hb,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Cell,Fintype.card_fun,Fintype.card_fin]
    push_cast
    field_simp
    ring
  have ha : (⋃ i ∈ (Finset.univ : Finset (Cell n)), S i) =ᵐ[σ] univ := by
    rw [ae_eq_univ_iff_measure_eq hm.nullMeasurableSet,measure_univ]
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    exact he
  filter_upwards [ha] with y hy
  have h : y ∈ ⋃ i ∈ (Finset.univ : Finset (Cell n)), S i :=
    Eq.mpr hy (mem_univ y)
  simpa only [mem_iUnion,Finset.mem_univ,exists_prop,true_and] using h

end Critical.Tangent.FreeSum
