import Critical.TangentThermalPreupdate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPrepatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Room
open Shot Shot.Backheat



variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i j : ℕ}
    (h : s.Room w) {z : ℕ → Ω} {x : UnitTorus} {R E F τ : ℝ} (hτ : 0 < τ)

/-- All updates act on the same restricted vector. Their radii only
have to fit the same large ball, so no cumulative support loss occurs. -/
theorem patch_preimage {g : UnitTorusL2} {u : UnitTorusDomain}
    (hi : i ≤ j) (hv : h.Vacant z x R (2*τ) i j)
    (hu : Screen.Supported u (testing R x)) (hg : ‖g‖ ≤ F) (he : ‖g-(u:UnitTorusL2)‖ ≤ E)
    (hr : Real.sqrt (s.grid.t j) ≤ R) (hj : j ≤ s.grid.k) :
    Tight hτ x (2*R) (Shot.price s i j*(F+E))
      (Shot.price s i j * (E + 2*leak ⌊A⌋₊ * (F+E)))
      ((s.potentialAt j w z-s.potentialAt i w z) g) := by
  have hn := (norm_nonneg _).trans hg
  have hs := (norm_nonneg _).trans he
  have hl : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  have h₀ : Confined x R (u:UnitTorusL2) := by
    filter_upwards [hu] with y hy
    exact fun hd => hy (fun h' => (not_le.mpr hd) h')
  have h₁ : ‖(u:UnitTorusL2)‖ ≤ F+E := by
    have hh := (norm_add_le _ _).trans (add_le_add hg ((norm_sub_rev _ _).le.trans he))
    rwa [add_sub_cancel] at hh
  have h₂ : Confined x (2*R) (0:UnitTorusL2) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
    exact fun _ => hy
  induction hi with
  | refl => exact ⟨0,h₂,by simp [Shot.price],by simp [Shot.price]⟩
  | @step l hle ih =>
    have hp : 0 ≤ priceAt s l := div_nonneg q.setup.nonneg (s.grid.pos _).le
    have hh := ih (fun k hk => hv k (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.trans (Nat.lt_succ_self l)⟩))
      ((Real.sqrt_le_sqrt (s.grid.step l hj).1).trans hr) (Nat.le_of_succ_le hj)
    have hk : ‖s.update l (h.mask l z)‖ ≤ priceAt s l := by
      refine (update_norm s l (h.mask l z) zero_le_one ?_).trans_eq (mul_one _)
      intro y
      have hy : h.mask l z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
      rw [abs_of_nonneg hy.1]
      exact hy.2
    have h₃ : Tight hτ x (2*R) (priceAt s l*(F+E)) (priceAt s l*(2*leak ⌊A⌋₊*(F+E)))
        (s.update l (h.mask l z) (u:UnitTorusL2)) := by
      rcases le_or_gt (2*τ) (s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2) with ht|ht
      · exact cut_update h l z hτ ht hr h₀ h₁
      have hq := quiet_insert s l (h.mask l z) hu
        (hv l (Finset.mem_Ico.mpr ⟨hle, Nat.lt_succ_self l⟩) ht)
      exact ⟨0,h₂,by rw [norm_zero]; positivity,by rw [hq,map_zero,sub_zero,norm_zero]; positivity⟩
    have hd : ‖s.update l (h.mask l z) g - s.update l (h.mask l z) (u:UnitTorusL2)‖ ≤
        priceAt s l*E := by
      rw [← map_sub]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hk he (norm_nonneg _) hp))
    rw [h.evolve,add_sub_right_comm,ContinuousLinearMap.add_apply,
      Shot.price,Finset.sum_Ico_succ_top hle,add_mul,add_mul,mul_add (priceAt s l) E]
    exact hh.join (h₃.perturb hd)

end Room
end Gauge
end Critical.Shield.Method.Vary
