import PaperAlignment.PowerPeakRegions

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

theorem exp_cost (s : Setup β) (hc : 0 < c) (H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ N in atTop, ∀ {τ : ℝ} (r : Mesh s N τ),
      (r.k:ℝ)*(Real.exp (5*N)*(((5*extent c N)^4)^k*Real.exp (-c*N)^k)) ≤
        Real.exp (-H*N) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((|H|+6)/(c/2))
  have hh : |H|+6 ≤ c/2*k := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hk).le
  let L := |s.loss.K| * (5^4)^k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 1 zero_lt_one).const_mul L
  rw [mul_zero] at ht
  refine ⟨k,by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk),?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (0:ℝ)]
    with N he hn
  intro τ r
  rw [Real.rpow_one] at he
  have hc : (r.k:ℝ) ≤ |s.loss.K| * N :=
    r.count.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn)
  have heq : ((5*extent c N)^4)^k*Real.exp (-c*N)^k =
      (5^4)^k * Real.exp (-(c/2*k)*N) := by
    unfold extent
    rw [mul_pow,mul_pow, mul_assoc,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
      ← Real.exp_add]
    push_cast
    congr 2
    ring
  have hs : Real.exp (5*N+ (-(c/2*k)*N)) ≤ Real.exp (-(1:ℝ)*N + -H*N) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hh hn,
      mul_le_mul_of_nonneg_right (le_abs_self H) hn])
  rw [heq]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  calc
    _ = L*N*Real.exp (5*N+ (-(c/2*k)*N)) := by unfold L; rw [Real.exp_add]; ring
    _ ≤ L*N*Real.exp (-(1:ℝ)*N + -H*N) :=
      mul_le_mul_of_nonneg_left hs (by unfold L; positivity)
    _ ≤ Real.exp (-H*N) := by
      rw [Real.exp_add,← mul_assoc, mul_assoc L]
      exact mul_le_of_le_one_left (Real.exp_pos _).le he.le

def DenseScaled {N : ℝ} {Z : Type} (c : ℝ) (r : Mesh s N τ) (Y : ∀ j, Fin (r.tiles j).n → Set Z)
    (K : ℝ) (z : Z) :=
  ∀ j < r.k, (r.tiles j).localCount (fun i => z ∈ Y j i) (extent c N) K

theorem dense_scaled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (s : Setup β) (H : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ A in atTop, ∀ {τ : ℝ} (r : Mesh s A τ)
      (Y : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)),
      (∀ j < r.k, ((r.tiles j).n:ℝ) ≤ Real.exp (5*A)) →
      ArrayLocal W r Y M κ c (H+10) →
      (ν₀).real {z | ¬ DenseScaled c r Y K z} ≤ Real.exp (-H*A) := by
  obtain ⟨k,hk,hprice⟩ := exp_cost s hc H
  let T := (k:ℝ)*(2*(2*M+1)+1)^4
  refine ⟨T,by unfold T;positivity,?_⟩
  filter_upwards [hprice,eventually_ge_atTop (0:ℝ)] with A hcost hA τ r Y hcount hy
  let D := extent c A
  let E (j : ℕ) := {z | ¬ (r.tiles j).localCount (fun u => z ∈ Y j u) D T}
  have hsub : {z | ¬ DenseScaled c r Y T z} ⊆ ⋃ j ∈ Finset.range r.k, E j := by
    intro z hz
    refine Classical.byContradiction fun he => hz ?_
    intro j hj
    exact Classical.byContradiction fun h => he (Set.mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr hj,h⟩)
  have cost (j) (hj : j < r.k) :
      (ν₀).real (E j) ≤ Real.exp (5*A)*(((5*D)^4)^k*Real.exp (-c*A)^k) := by
    have hd : 1 ≤ D := Real.one_le_exp_iff.mpr (by positivity)
    exact (single_layer hM hd hy j hj k).trans
      (mul_le_mul_of_nonneg_right (hcount j hj) (by positivity))
  refine (measureReal_mono hsub).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun j hj => cost j (Finset.mem_range.mp hj))).trans ?_))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact hcost r

variable {N K : ℝ} {Z : Type} {J : ℕ} {r : Mesh s N τ} {Y : ∀ j, Fin (r.tiles j).n → Set Z} {z : Z}

theorem totals_scaled (hK : 0 ≤ K) (hn : 4 ≤ N) (d : ℕ)
    (hd : N^(2*d+2) ≤ extent c N)
    (h : PointCount r Y (N^(2*d+2)-2) J z)
    (he : DenseScaled c r Y K z) : TotalCount r Y d (J*K) z := by
  intro x b hb
  obtain ⟨t,ht,ht'⟩ := h x
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  let I := (Finset.range r.k).filter (fun j =>
        b/(N^d) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ N^d*b)
  let F (j : ℕ) := (r.tiles j).litNear (fun u => z ∈ Y j u) x (4*N^d*b)
  have hc : ∀ j ∈ I, ((F j).card:ℝ) ≤ if j ∈ t then K else 0 := by
    intro j hj
    obtain ⟨hj',hb',_⟩ := Finset.mem_filter.mp hj
    have hjk := Finset.mem_range.mp hj'
    have hw := Real.sqrt_pos.mpr (r.pos (j+1))
    have hr : 4*N^d*b ≤ (N^(2*d+2)-2)*Real.sqrt (r.t (j+1)) := by
      have hh := (div_le_iff₀ (by positivity)).mp hb'
      have h₀ : 4*N^d*N^d ≤ N^(2*d+2)-2 := by
        rw [pow_add,mul_comm 2 d,pow_mul]
        have h₁ : 16 ≤ N^2 := by nlinarith only [hn]
        nlinarith only [one_le_pow₀ (n:=d) hn',
          mul_le_mul_of_nonneg_left h₁ (sq_nonneg (N^d))]
      exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*N^d by positivity)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₀ hw.le))
    by_cases hmem : j ∈ t
    · rw [if_pos hmem]
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (he j hjk x)
      intro u hu
      obtain ⟨hu',hz⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hu
      exact ((r.tiles j).litNear_iff _ _ _ _).mpr
        ⟨hu'.trans_le (hr.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hw.le)),hz⟩
    rw [if_neg hmem]
    have h₀ : F j = ∅ := by
      ext u
      refine iff_of_false ?_ (by simp)
      intro hu
      obtain ⟨hu',hz⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hu
      exact hmem (ht' j hjk u (hu'.le.trans hr) hz)
    simp [h₀]
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card ?_).trans ht)) hK
  exact fun _ hj => (Finset.mem_filter.mp hj).2

theorem all_scaled (hK : 0 ≤ K) (hs : extent c N * Real.exp (-β*N) ≤ 1/2)
    (he : DenseScaled c r Y K z) : AllRadii r Y (8^4*K) (c/2) z := by
  intro j hj x b hb
  let w := Real.sqrt (r.t (j+1))
  let D := extent c N
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hD : 0 < D := Real.exp_pos _
  have hb' : 0 < b := hw.trans_le hb
  have hh : w ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have hu : D*w ≤ 1/2 := (mul_le_mul_of_nonneg_left hh hD.le).trans hs
  have hh' := (r.tiles j).inflating _ hw hD hu hK (show 0 < 4*b by positivity) x (he j hj)
  have heq : Real.exp (-(c/2)*N) = (D^4)⁻¹ := by
    unfold D extent
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    congr 1
    ring
  rw [heq]
  refine le_of_mul_le_mul_right (hh'.trans ?_) (show 0 < (2*(D*w))^4 by positivity)
  have hm : 2*(D*w+4*b) ≤ 4*(D*w) ∨ 2*(D*w+4*b) ≤ 16*b := by
    rcases le_total (4*b) (D*w) with h|h
    · exact Or.inl (by linarith only [h])
    exact Or.inr (by linarith only [h])
  have hg : K*(2*(D*w+4*b))^4 ≤ K*((8*(2*(D*w)))^4+(16*b)^4) := by
    apply mul_le_mul_of_nonneg_left _ hK
    rcases hm with hm|hm
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity)
        (by linarith only [hm,mul_pos hD hw]) 4) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hm 4)
  refine hg.trans_eq ?_
  change _ = 8^4*K*(1+(b/w)^4*(D^4)⁻¹)*(2*(D*w))^4
  field_simp
  ring

end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

open private extent_power from PaperAlignment.ClusterComplete

theorem grid_counts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (s : Setup β) (hH : 0 ≤ H) (hM : 0 < M) (hκ : 0 < κ) (hc : 0 < c) (hb : c ≤ β) :
    ∃ (J : ℕ) (K C : ℝ), 0 < J ∧ 0 < K ∧ 0 < C ∧
    ∀ d : ℝ, ∀ᶠ A in atTop, ∀ {τ : ℝ} (r : Mesh s A τ)
      (Y : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)),
      (∀ j < r.k, ((r.tiles j).n:ℝ) ≤ Real.exp (5*A)) →
      ArrayLocal W r Y M κ c (H+10) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-H*A) ∧
      ∀ z ∉ E, PointCount r Y (A^(2*⌈d⌉₊+2)-2) J z ∧
        PolynomialCount r Y d K z ∧ AllRadii r Y C (c/2) z := by
  obtain ⟨J,hJ,hlevels⟩ := priced_levels W s hH hM hκ hc
  obtain ⟨U,hU,hlocal⟩ := dense_scaled (κ:=κ) W s H hM hc
  refine ⟨J,J*U,8^4*U,hJ,by positivity,by positivity,?_⟩
  intro d
  let l := 2*⌈d⌉₊+2
  filter_upwards [hlevels l,hlocal,extent_power hc l,extent_small hc,eventually_ge_atTop (4:ℝ)]
    with A h₁ h₂ hd hs hA τ r Y hcount hy
  have hp := h₁ r Y hcount hy
  have hq := h₂ r Y hcount hy
  let E := {z | ¬ PointCount r Y (A^l-2) J z} ∪ {z | ¬ DenseScaled c r Y U z}
  have hm : (ν₀).real E ≤ 2*Real.exp (-H*A) :=
    (measureReal_union_le _ _).trans ((add_le_add hp hq).trans_eq (two_mul _).symm)
  refine ⟨toMeasurable (ν₀) E,measurableSet_toMeasurable _ _,?_,?_⟩
  · rwa [Measure.real,measure_toMeasurable]
  intro z hz
  have h := not_or.mp (show z ∉ E from fun he => hz (subset_toMeasurable _ E he))
  have hL : PointCount r Y (A^l-2) J z := not_not.mp h.1
  have hD : DenseScaled c r Y U z := not_not.mp h.2
  have he : extent c A * Real.exp (-β*A) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hb) (by linarith))) (Real.exp_pos _).le).trans hs
  exact ⟨hL,poly_count (by linarith) (totals_scaled hU.le hA _ hd hL hD),
    all_scaled hU.le he hD⟩
end Critical.Shield.Spatial.PulsePeak
end
