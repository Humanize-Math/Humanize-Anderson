import Critical.TransitFrozenChoice
import Critical.TransitFixedReading
import Critical.TransitHeatNested
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedNestedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} 
open Room
open scoped ContinuousMap

/-- Only three properties of the physical feedback derivative are needed
on the selected finite interval. The decision symbol may be frozen. -/
structure Response (h : s.Room w) (a : HeatSymbol) (z : ℕ → Ω) (v : Input)
    (V : ℕ → UnitTorusOperator) (Q : ℕ → C(UnitTorus,ℝ)) (i j : ℕ) : Prop where
  silent : ∀ l ∈ Finset.Ico i j, ∀ x, h.frozenMask l z x = 0 → Q l x = 0
  gain : ∀ l ∈ Finset.Ico i j, ∀ {M : ℝ}, 0 ≤ M → ∀ x,
    (∀ y, dist y x ≤ Real.sqrt (s.grid.t (l+1)) →
      ‖vectorRate h a l z v (V l) y‖ ≤ M) → |Q l x| ≤ responseGain m * M
  evolve : ∀ l ∈ Finset.Ico i j, V (l+1) = V l + s.update l (Q l)

theorem Response.charges {h : s.Room w} {a : HeatSymbol} {z : ℕ → Ω} {v : Input}
    {V : ℕ → UnitTorusOperator} {Q : ℕ → C(UnitTorus,ℝ)} {i r : ℕ}
    (b : Response h a z v V Q i j) (hil : i ≤ r) (hlj : r ≤ j) :
    V r - V i = ∑ l ∈ Finset.Ico i r, s.update l (Q l) := by
  rw [← Finset.sum_Ico_sub V hil]
  refine Finset.sum_congr rfl ?_
  intro l hl
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
  rw [b.evolve l (Finset.mem_Ico.mpr ⟨hl,hu.trans_le hlj⟩),add_sub_cancel_left]

private theorem floor_scale (hA : 256 ≤ A) : A ≤ (⌊A⌋₊:ℝ)^2/16 := by
  have hh : A ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one A).le
  nlinarith only [hh,hA,sq_nonneg ((⌊A⌋₊:ℝ)-16)]


/-- At every small active layer one may reuse the same empty interval.
The convolution and the truncation enlarge the test ball by at most
two radii for each step. -/
theorem nested_window (h : s.Room w) {i n : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (ht : A*s.grid.t (i+1) ≤ s.grid.t (j+1))
    (ha : 2 ≤ aperture A n) (z : ℕ → Ω) (x : UnitTorus)
    (hv : h.FrozenVacant z x (A^2*Real.sqrt (s.grid.t (j+1))) (s.grid.t (i+1)/8) i j)
    {I : Finset ℕ} (hn : I.card ≤ n) (hs : I ⊆ Finset.Ico i j)
    (ho : h.FrozenNear z x (A^2*Real.sqrt (s.grid.t (j+1))) i j I)
    (v : Input) (V : ℕ → UnitTorusOperator)
    {a : HeatSymbol} {Q : ℕ → C(UnitTorus,ℝ)} (resp : Response h a z v V Q i j)
    {M L : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (step : ∀ l, i < l → l ≤ j → A*s.grid.t (i+1) ≤ s.grid.t (l+1) →
      ∀ y, let R := aperture A n*Real.sqrt (s.grid.t (l+1))
        24*R + dist y x ≤ 24*(A^2*Real.sqrt (s.grid.t (j+1))) →
        h.FrozenVacant z y R (s.grid.t (i+1)/8) i l →
        ∀ U : ℝ, 0 ≤ U →
        Active s Q y R i l (fun _ => responseGain m*U) →
        ‖vectorRate h a l z v (V l) y‖ ≤ M + L*U) :
    ‖vectorRate h a j z v (V j) x‖ ≤ (1+L)^n * M := by
  let r (l : ℕ) := Real.sqrt (s.grid.t (l+1))
  let J := I.filter fun k => A*s.grid.t (i+1) ≤ s.grid.t (k+1)
  have he : 0 ≤ aperture A n := (by norm_num : (0:ℝ) ≤ 2).trans ha
  have hs' : ((n:ℝ)+1)*(2*aperture A n*r j) ≤ A^2*r j := by
    unfold aperture
    exact le_of_eq (by field_simp; ring)
  refine cascade (I := J) (j := j) (fun l y => ‖vectorRate h a l z v (V l) y‖)
    x ((Finset.card_filter_le _ _).trans hn) (mul_nonneg (mul_nonneg (by norm_num) he) (Real.sqrt_nonneg _)) hm hl hs' ?_
  intro l hl' y hy U hu H
  have hg : i < l ∧ l ≤ j ∧ A*s.grid.t (i+1) ≤ s.grid.t (l+1) := by
    rcases Finset.mem_insert.mp hl' with rfl|hmem
    · exact ⟨hi,le_rfl,ht⟩
    obtain ⟨hI,hg⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hi',hj'⟩ := Finset.mem_Ico.mp (hs hI)
    refine ⟨lt_of_le_of_ne hi' ?_,hj'.le,hg⟩
    rintro rfl
    exact (not_lt.mpr hg) (lt_mul_of_one_lt_left (s.grid.pos _) (by linarith only [s.large]))
  have hlj := hg.2.1
  have hm' : r l ≤ r j := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hlj) hj)
  have hr : aperture A n*r l ≤ aperture A n*r j := mul_le_mul_of_nonneg_left hm' he
  have hR : aperture A n*r j ≥ 0 := mul_nonneg he (Real.sqrt_nonneg _)
  have hball (k : ℕ) (_hk : k < l) (a : UnitTorus)
      (hd : dist a y ≤ aperture A n*r l + r k/10) :
      dist a x ≤ A^2*r j + r k/10 := by
    linarith only [dist_triangle a y x,hy,hr,hR,hd]
  refine step l hg.1 hlj hg.2.2 y ?_ ?_ U hu ?_
  · linarith only [hy,hr,hR,dist_nonneg (x := y) (y := x)]
  · intro k hk he' a hd
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
    exact hv k (Finset.mem_Ico.mpr ⟨hk₁,hk₂.trans_le hlj⟩) he' a (hball k hk₂ a hd)
  intro k hk
  refine ⟨mul_nonneg (responseGain_nonneg _) hu,?_⟩
  intro a hd
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
  have hkj := hk₂.trans_le hlj
  have hu' : k ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨hk₁,hkj⟩
  by_cases hne : h.frozenMask k z a = 0
  · rw [resp.silent k hu' a hne,abs_zero]
    exact mul_nonneg (responseGain_nonneg _) hu
  have hd' := hball k hk₂ a hd
  have hJ : k ∈ J := by
    refine Finset.mem_filter.mpr ⟨ho k hu' a hd' hne,?_⟩
    have hg' := le_of_not_gt (fun he' => hne (hv k hu' he' a hd'))
    have hw := (le_div_iff₀ (sq_pos_of_pos s.rolling_good.2.1.1)).mp hg'
    have hq := mul_le_mul_of_nonneg_right (floor_scale s.large) (s.grid.pos (i+1)).le
    linarith only [hq,hw,s.grid.pos (k+1)]
  refine resp.gain k hu' hu a ?_
  intro b hb
  have hkj' : r k ≤ r j := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hkj.le) hj)
  have hr' := mul_le_mul_of_nonneg_right ha (show 0 ≤ r j from Real.sqrt_nonneg _)
  exact H k hJ hk₂ b (by
    change dist b a ≤ r k at hb
    change dist a y ≤ aperture A n*r l + r k/10 at hd
    linarith only [dist_triangle b a y,hb,hd,hr,hkj',hr',Real.sqrt_nonneg (s.grid.t (j+1))])

end Reference
end Critical.Shield.Frozen
