import Critical.TransitHeatCascade

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatReachInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

private theorem scale_floor (hA : 256 ≤ A) : A ≤ (⌊A⌋₊:ℝ)^2/16 := by
  have hh : A ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one A).le
  nlinarith only [hh,hA,sq_nonneg ((⌊A⌋₊:ℝ)-16)]

namespace Room

/-- A terminal test can sample any of the earlier actual mask derivatives in
its own small ball. One additional spatial step covers the first convolution. -/
theorem reach (h : s.Room w) {i n : ℕ} (hj : j < s.grid.k) {a : ℕ} (hi : i < a) (hj' : a ≤ j)
    (ht : A*s.grid.t (i+1) ≤ s.grid.t (a+1))
    (ha : 2 ≤ aperture A (n+1)) (z : ℕ → Ω) (x : UnitTorus)
    (hv : h.Vacant z x (A^2*Real.sqrt (s.grid.t (j+1))) (s.grid.t (i+1)/8) i j)
    {I : Finset ℕ} (hn : I.card ≤ n) (hs : I ⊆ Finset.Ico i j)
    (ho : h.NearLayers z x (A^2*Real.sqrt (s.grid.t (j+1))) i j I)
    (v : Input) (V : ℕ → UnitTorusOperator)
    (u : UnitTorus) (hu' : dist u x ≤ 2*aperture A (n+1)*Real.sqrt (s.grid.t (j+1)))
    {M L : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (step : ∀ l, i < l → l ≤ j → A*s.grid.t (i+1) ≤ s.grid.t (l+1) →
      ∀ y, let R := aperture A (n+1)*Real.sqrt (s.grid.t (l+1))
        24*R + dist y x ≤ 24*(A^2*Real.sqrt (s.grid.t (j+1))) →
        h.Vacant z y R (s.grid.t (i+1)/8) i l →
        ∀ U : ℝ, 0 ≤ U →
        h.ActiveMajor z v V y R i l (fun _ => responseGain m*U) →
        ‖h.vectorRate l z v (V l) y‖ ≤ M + L*U) :
    ‖h.vectorRate a z v (V a) u‖ ≤ (1+L)^n * M := by
  let r (l : ℕ) := Real.sqrt (s.grid.t (l+1))
  let J := I.filter fun k => A*s.grid.t (i+1) ≤ s.grid.t (k+1)
  have he : 0 ≤ aperture A (n+1) := (by norm_num : (0:ℝ) ≤ 2).trans ha
  have hs' : ((n:ℝ)+1)*(2*aperture A (n+1)*r j) ≤ A^2*r j - 2*aperture A (n+1)*r j := by
    unfold aperture
    push_cast
    exact le_of_eq (by field_simp; ring)
  refine cascade (I := J) (j := a) (fun l y => ‖h.vectorRate l z v (V l) y‖)
    u ((Finset.card_filter_le _ _).trans hn) (mul_nonneg (mul_nonneg (by norm_num) he) (Real.sqrt_nonneg _)) hm hl hs' ?_
  intro l hl' y hy' U hu H
  have hy : dist y x + 2*aperture A (n+1)*r j ≤ A^2*r j := by
    change dist u x ≤ 2*aperture A (n+1)*r j at hu'
    linarith only [hy',hu',dist_triangle y u x]
  have hg : i < l ∧ l ≤ j ∧ A*s.grid.t (i+1) ≤ s.grid.t (l+1) := by
    rcases Finset.mem_insert.mp hl' with rfl|hmem
    · exact ⟨hi,hj',ht⟩
    obtain ⟨hI,hg⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hi',hj'⟩ := Finset.mem_Ico.mp (hs hI)
    refine ⟨lt_of_le_of_ne hi' ?_,hj'.le,hg⟩
    rintro rfl
    exact (not_lt.mpr hg) (lt_mul_of_one_lt_left (s.grid.pos _) (by linarith only [s.large]))
  have hlj := hg.2.1
  have hm' : r l ≤ r j := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hlj) hj)
  have hr : aperture A (n+1)*r l ≤ aperture A (n+1)*r j := mul_le_mul_of_nonneg_left hm' he
  have hR : aperture A (n+1)*r j ≥ 0 := mul_nonneg he (Real.sqrt_nonneg _)
  have hball (k : ℕ) (_hk : k < l) (a : UnitTorus)
      (hd : dist a y ≤ aperture A (n+1)*r l + r k/10) :
      dist a x ≤ A^2*r j + r k/10 := by
    linarith only [dist_triangle a y x,hy,hr,hR,hd]
  refine step l hg.1 hlj hg.2.2 y ?_ ?_ U hu ?_
  · linarith only [hy,hr,hR,dist_nonneg (x := y) (y := x)]
  · intro k hk he' a hd
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
    exact hv k (Finset.mem_Ico.mpr ⟨hk₁,hk₂.trans_le hlj⟩) he' a (hball k hk₂ a hd)
  intro k hk
  refine ⟨mul_nonneg (responseGain_nonneg _) hu,?_⟩
  intro a hd hne
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
  have hkj := hk₂.trans_le hlj
  have hu' : k ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨hk₁,hkj⟩
  have hd' := hball k hk₂ a hd
  have hJ : k ∈ J := by
    refine Finset.mem_filter.mpr ⟨ho k hu' a hd' hne,?_⟩
    have hg' := le_of_not_gt (fun he' => hne (hv k hu' he' a hd'))
    have hw := (le_div_iff₀ (sq_pos_of_pos s.rolling_good.2.1.1)).mp hg'
    have hq := mul_le_mul_of_nonneg_right (scale_floor s.large) (s.grid.pos (i+1)).le
    linarith only [hq,hw,s.grid.pos (k+1)]
  refine h.local_sensor z v (V k) hu a ?_
  intro b hb
  have hkj' : r k ≤ r j := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hkj.le) hj)
  have hr' := mul_le_mul_of_nonneg_right ha (show 0 ≤ r j from Real.sqrt_nonneg _)
  exact H k hJ hk₂ b (by
    change dist b a ≤ r k at hb
    change dist a y ≤ aperture A (n+1)*r l + r k/10 at hd
    linarith only [dist_triangle b a y,hb,hd,hr,hkj',hr',Real.sqrt_nonneg (s.grid.t (j+1))])
end Room

end Gauge
end Critical.Shield.Method.Vary
