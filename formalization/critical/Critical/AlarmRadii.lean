import Critical.AlarmTail
import Critical.AlarmHeatMagnitude
import Critical.AlarmCellBound

/-! Selection of the radii, uniform in the number of retained layers.
The magnitudes of the raw potentials need only admit the crude
microscopic exponential bound. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method

private theorem radii {κ : ℝ} (hk : 0 < κ) :
    ∃ D S : ℝ, 0 < D ∧ D ≤ S ∧ ∀ L : ℝ, 1 ≤ L →
      -(2*κ/3)*(D*L) ≤ -(160*L) ∧
      1+κ*(1+2*Real.pi*(D*L+1))-(2*κ/3)*(S*L) ≤ -(160*L) := by
  let c := 2*κ/3
  have hc : 0 < c := by unfold c; positivity
  let D := 160/c
  have hp : 0 < D := by unfold D; positivity
  let A := 1+κ*(1+2*Real.pi*(D+1))
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨D,D+A/c,hp,le_add_of_nonneg_right (by positivity),?_⟩
  intro L hL
  have h₀ : (2*κ/3)*(D*L) = 160*L := by
    change c*(160/c*L) = _
    field_simp
  have h₁ : (2*κ/3)*((D+A/c)*L) = 160*L+A*L := by
    change c*((160/c+A/c)*L) = _
    field_simp
    ring
  refine ⟨by rw [neg_mul,h₀],?_⟩
  rw [h₁]
  unfold A
  linarith only [hL,mul_le_mul_of_nonneg_left hL hk.le,
    mul_le_mul_of_nonneg_left hL (mul_pos hk Real.pi_pos).le]

private theorem microscopic_cost (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*L) ≤ w →
      B*w⁻¹^2 ≤ Real.exp (12*L) := by
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < (6:ℝ) by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop B)] with L hL
  intro w hw
  change B ≤ Real.exp (6*L) at hL
  refine (mul_le_mul hL (pow_le_pow_left₀ (inv_nonneg.mpr ((Real.exp_pos _).le.trans hw))
    (inv_anti₀ (Real.exp_pos _) hw) 2) (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_neg,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

private theorem tail_cost :
    ∀ᶠ L : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*L) ≤ w →
      2*(Real.exp (12*L))^2*(3*(Real.exp (12*L))^3*Real.exp (-(160*L))) ≤
        w^2*L^(-60:ℝ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (60:ℝ) 94 (by norm_num)).const_mul 6
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds zero_lt_one)]
    with L hL he
  intro w hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hw 2) (by positivity))
  rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_right he.le (Real.exp_pos (-6*L)).le
  rw [one_mul,mul_assoc 6 _ _,mul_assoc,← Real.exp_add] at he'
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [show 2*(-3*L) = -6*L by ring]
  refine le_trans (le_of_eq ?_) he'
  rw [show -94*L + -6*L = (2*(12*L)) + ((3*(12*L)) + -(160*L)) by ring,
    Real.exp_add,Real.exp_add]
  ring

variable {α δ B : ℝ}

theorem kernel_estimates (hα : 0 < α) (γ : ℝ) (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ A S : ℝ, 0 ≤ A ∧ 0 < S ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {w : ℝ} (_hw : 0 < w), Real.exp (-3*L) ≤ w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ γ*w^2 → 2*t ≤ 1 → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {j : ℕ} (p : Tape j → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      (∀ u, Decay.Prepared (p u).U w B) → (∀ u, Travels (p u).U w) →
      (∀ u, ‖(p u).U‖ ≤ Real.exp (12*L)) →
      (∀ f, Measurable (fun u => (p u).effective f)) →
      ∀ R : ℝ, (∀ z u v, (∀ l, ∀ y ∈ testing R z, (u l y).re = (v l y).re) →
        ∀ x ∈ testing (w/2) z, ∀ f, Inside f x (S*L*w) → (p u).U f = (p v).U f) →
      CellsAt (fun u => (p u).effective) ht
        w (A*w⁻¹^6) (w^2*L^(-60:ℝ)) ((2*S+2)*L*w) R := by
  obtain ⟨κ,hκ,hwgt⟩ := matrix_transfer hd hB
  obtain ⟨D,S,hD,hDS,hr⟩ := radii hκ
  obtain ⟨A,hA,hmag⟩ := heat_magnitude_interval hα hd
  obtain ⟨K,_,hk⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval (β := γ) hα hκ.le
  have hS := hD.trans_le hDS
  refine ⟨A,S,hA,hS,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),microscopic_cost A,microscopic_cost K,
    microscopic_cost (2/δ),tail_cost] with L hL hA' hK hδ hcost
  intro w hw h₀ hu hπ t ht h₁ h₂ hα' G hG j p hp htrav hU hm R hloc
  let M := Real.exp (12*L)
  let H (x : UnitTorus) : UnitTorusL2 := physicalHeatVector ht x
  let E := 3*M^3*Real.exp (-(160*L))
  have hL' := zero_lt_one.trans_le hL
  have hM : 1 ≤ M := Real.one_le_exp_iff.mpr (by positivity)
  have hM' := zero_le_one.trans hM
  have hT : 2/δ*w^2 ≤ M := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw.le (le_trans hu ((one_le_inv₀ hw).mpr hu)) 2)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.le)).trans (hδ w h₀)
  have hR (u) : ‖(p u).step.R‖ ≤ M := by
    refine ((p u).R_norm hd).trans (le_trans ?_ hT)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg w]) hd.le
  have hh (u) := hmag hw ht h₁ hα' (p u)
  have hh₁ (u x) : ‖H x‖ ≤ M := ((hh u).1 x).trans (hA' w h₀)
  have hh₂ (u x) : ‖(p u).state (H x)‖ ≤ M := ((hh u).2.1 x).trans (hA' w h₀)
  have hh₃ (x) : ‖Decay.weight (screeningDistanceWeight x w κ) (H x)‖ ≤ M := by
    have hh' := hk hw ht hu hα' h₁ h₂ x univ MeasurableSet.univ
    rw [restrictedTorusL2_univ] at hh'
    exact hh'.trans (hK w h₀)
  obtain ⟨hr₁,hr₂⟩ := hr L hL
  have hrs := mul_le_mul_of_nonneg_right hDS hL'.le
  have hc (u x) : Close ((p u).state (H x)) x (S*L*w) E :=
    close_state hw hu hκ.le (hwgt hw hu hπ hG (p u) (hp u)) hT hM
      (hU u) (hR u) (htrav u) (hh₁ u x) (hh₃ x) hrs hr₁ hr₂
  have hc' (x) : Close (H x) x (S*L*w) E := by
    obtain ⟨f,hf,hf',he⟩ := close_source hw hu hκ.le (D*L) (hh₃ x)
    refine ⟨f,hf.mono (mul_le_mul_of_nonneg_right hrs hw.le),hf',?_⟩
    unfold E
    rw [mul_comm (3*M^3)]
    refine he.trans (mul_le_mul (Real.exp_le_exp.mpr hr₁) ?_ hM' (Real.exp_pos _).le)
    exact (le_self_pow₀ hM (by norm_num : (3:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine ⟨hm,by positivity,by positivity,by positivity,fun u => (hh u).2.2,?_,?_⟩
  · intro u x y hxy
    have hs : S*L*w+w+S*L*w < dist x y := by
      linarith only [hxy,hw,mul_le_mul_of_nonneg_right hL hw.le]
    exact (far_pair hM' (hU u) (htrav u) (hh₂ u x) (hh₁ u y) (hc u x) (hc' y) hs).trans
      (hcost w h₀)
  · intro z u v huv x hx y
    exact (local_pair hM' (hU u) (hU v) (physicalHeatDomain ht x) (hh₂ v y)
      (hc u x) (hloc z u v huv x hx)).trans (hcost w h₀)

end Critical.Shield.Alarm
