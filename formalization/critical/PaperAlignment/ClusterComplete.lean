import PaperAlignment.ClusterLists
import PaperAlignment.ClusterCounts
import PaperAlignment.SmallActivation

/-! Appendix T. The constants for all three counts are chosen before the
polynomial exponent. One common measurable exception controls every box,
every centre and every scale on the scheduled list. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance clusterCompleteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial


open Classical Cloud

def PolynomialCount {Z : Type} {τ : ℝ} {s : Setup β} (r : Mesh s N τ)
    (Y : ∀ j, Fin (r.tiles j).n → Set Z) (d K : ℝ) (z : Z) :=
  ∀ x : UnitTorus, ∀ b : ℝ, 0 < b →
    ∑ j ∈ (Finset.range r.k).filter (fun j =>
        b/(N^d) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ N^d*b),
      (((r.tiles j).litNear (fun u => z ∈ Y j u) x (4*N^d*b)).card:ℝ) ≤ K

theorem poly_count {Z : Type} {τ : ℝ} {s : Setup β} {r : Mesh s N τ}
    {Y : ∀ j, Fin (r.tiles j).n → Set Z} {d : ℝ} {z : Z} (hn : 1 ≤ N)
    (h : TotalCount r Y ⌈d⌉₊ K z) : PolynomialCount r Y d K z := by
  intro x b hb
  have hh : N^d ≤ N^⌈d⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil d)
  have hn' := zero_lt_one.trans_le hn
  have h₀ := div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos hn' d) hh
  have h₁ := mul_le_mul_of_nonneg_right hh hb.le
  let I := (Finset.range r.k).filter (fun j =>
    b/(N^⌈d⌉₊) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ N^⌈d⌉₊*b)
  have hsub : (Finset.range r.k).filter (fun j =>
      b/(N^d) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ N^d*b) ⊆ I := by
    intro j hj
    obtain ⟨hj,hl,hu⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,h₀.trans hl,hu.trans h₁⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
    ((Finset.sum_le_sum ?_).trans (h x b hb))
  intro j _
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hl,ha⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hi
  exact ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨hl.trans_le
    (by linarith only [h₁]),ha⟩

private theorem extent_power (hβ : 0 < β) (d : ℕ) :
    ∀ᶠ N in atTop, N^d ≤ extent β N := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) (β/8) (by positivity)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N he
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),
    one_mul] at he
  exact he.le

private theorem origin_x {a : Course (Space Ω) m} (h : a.Origin W φ L B) :
    |a.x| ≤ 2*β/1000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,rfl⟩ := h
  exact hx

theorem paper_clusters (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L+1)
    (hu : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ A J : ℝ, ∃ (M : ℕ) (K C : ℝ), 0 < M ∧ 0 < K ∧ 0 < C ∧
      ∀ d : ℝ, ∀ᶠ N in atTop,
      ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro (L+1) B i)),
      let a := physical W φ m (L+1) B N i c x hG hn r
      let Y := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
      AdmissibleRecord W φ q m L B J a → withinCap a P (A*a.i.variance) a.r.k →
      ∃ E : Set (Space Ω), MeasurableSet E ∧ (supply P).real E ≤ 2*Real.exp (-H*N) ∧
      ∀ z ∉ E, PointCount r Y (N^(2*⌈d⌉₊+2)-2) M z ∧
        PolynomialCount r Y d K z ∧ AllRadii r Y C (β/2) z := by
  filter_upwards [list_inputs W φ L hl hu (show 0 ≤ H+10 by linarith),
    eventually_gt_atTop (0:ℝ)] with B he hb
  intro q m f hh hδ A J
  obtain ⟨κ,hκ,ht⟩ := he q m f hh hδ A J
  obtain ⟨M,hM,hm⟩ := m.all_levels_rare W φ f.profiles hl hb hH (half_pos hκ) hκ
  obtain ⟨U,hU,hk⟩ := m.dense_rare W φ f.profiles hl hb H
  refine ⟨M,M*U,8^4*U,hM,by positivity,by positivity,?_⟩
  intro d
  let l := 2*⌈d⌉₊+2
  filter_upwards [ht,hm l,hk,extent_power q.beta l,extent_small q.beta,eventually_ge_atTop (4:ℝ)]
    with N ht hm hk hd hs hN
  intro i c x G hG hn r a Y ha hc
  obtain ⟨h₀,h₁⟩ := ht hG hn r ha hc
  have hi : i.length = N := (scales ha).1.symm
  have h₂ := hm hG hn r ha.origin h₀ h₁
  have h₃ := hk hG hn r ha.origin h₀ hi (origin_x ha.origin)
  let E := {z | ¬ PointCount r Y (i.length^l-2) M z} ∪ {z | ¬ DenseBound r Y U z}
  have hp : (supply P).real E ≤ 2*Real.exp (-H*N) :=
    (measureReal_union_le _ _).trans ((add_le_add h₂ h₃).trans_eq (two_mul _).symm)
  refine ⟨toMeasurable (supply P) E,measurableSet_toMeasurable _ _,?_,?_⟩
  · rwa [Measure.real,measure_toMeasurable]
  intro z hz
  have h := not_or.mp (show z ∉ E from fun he => hz (subset_toMeasurable _ E he))
  have hL : PointCount r Y (i.length^l-2) M z := not_not.mp h.1
  have hD : DenseBound r Y U z := not_not.mp h.2
  have hL' : PointCount r Y (N^l-2) M z := by
    have hh : i.length^l-2 = N^l-2 := by rw [hi]
    rwa [hh] at hL
  exact ⟨hL',poly_count (by linarith only [hN]) (totals hU.le hN _ hd hL' hD),
    all_radii hU.le hs hD⟩

#print axioms paper_clusters
end Critical.Shield.Method
