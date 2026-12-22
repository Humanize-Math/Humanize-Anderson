import Critical.TangentThermalPrecut

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPreupdateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
namespace Backheat
open Finset



variable {f g : UnitTorusL2} {x : UnitTorus} {R S E F D M t n τ : ℝ} {hτ : 0 < τ}

theorem Tight.join (hf : Tight hτ x R M E f) (hg : Tight hτ x R D F g) :
    Tight hτ x R (M+D) (E+F) (f+g) := by
  obtain ⟨u,hu,hu',he⟩ := hf
  obtain ⟨v,hv,hv',hi⟩ := hg
  refine ⟨u+v,hu.add hv,(norm_add_le _ _).trans (add_le_add hu' hv'),?_⟩
  rw [map_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add he hi)

theorem Tight.perturb (hf : Tight hτ x R M E f) (hg : ‖g-f‖ ≤ D) :
    Tight hτ x R M (D+E) g := by
  obtain ⟨u,hu,hu',he⟩ := hf
  exact ⟨u,hu,hu',(norm_sub_le_norm_sub_add_norm_sub _ f _).trans (add_le_add hg he)⟩

open scoped ContinuousMap
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}

theorem cut_update (h : s.Room w) (l : ℕ) (z : ℕ → Ω) (hτ : 0 < τ)
    (hs : 2*τ ≤ s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2) (hr : Real.sqrt (s.grid.t (l+1)) ≤ R)
    (hf : Confined x R f) (hF : ‖f‖ ≤ F) :
    Tight hτ x (2*R) (priceAt s l*F) (priceAt s l*(2*leak ⌊A⌋₊*F))
      (s.update l (h.mask l z) f) := by
  let t := s.grid.t (l+1)
  have ht : 0 < t := s.grid.pos (l+1)
  have hn := s.rolling_good.2.1.1
  let hσ := div_pos ht (sq_pos_of_pos hn)
  let Φ := Sync.heat ht hn
  let Q := h.mask l z
  let u := ((priceAt s l:ℝ):ℂ) • Screen.multiplication Q (Φ f)
  let G : C(UnitTorus,ℂ) := ⟨fun y => (Q y:ℂ),Complex.continuous_ofReal.comp Q.continuous⟩
  have he : Confined x (R+Real.sqrt t/10) (Screen.multiplication Q (Φ f)) := by
    filter_upwards [cut_support hσ ht hf,torusMultiplication_coe G (Φ f)] with y hy hg
    intro hd
    change torusMultiplication G (Φ f) y = 0
    rw [hg,show Φ f y = 0 from hy hd,mul_zero]
  have h₀ : ‖Φ‖ ≤ 1 :=
    (Screen.CutHeat.of_radius hσ (by positivity : 0 < Real.sqrt t/20)
      (χ_measurable t) (χ_range t) (χ_inner ht)).contract
  have hm : ‖Screen.multiplication Q‖ ≤ 1 :=
    (Screen.multiplication_mask Q fun _ => ψ_range _).norm_le
  have hp : 0 ≤ priceAt s l := div_nonneg q.setup.nonneg ht.le
  have hv : ‖u‖ ≤ priceAt s l*F := by
    unfold u
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left
      ((((Screen.multiplication Q).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hm)).trans
        (((Φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h₀)).trans hF)) hp
  have hT := cut_back ht hn hτ hs (he.scale _) hv
  have hq : s.update l Q f = Φ u := by
    change Screen.correction q.setup.M t Φ (Screen.multiplication Q) f = _
    rw [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,show Φ.adjoint = Φ from Spatial.cropped_sym ht hn]
    exact (map_smul Φ _ _).symm
  obtain ⟨v,hv',hh,hv''⟩ := hT
  rw [hq]
  change Real.sqrt t ≤ _ at hr
  exact ⟨v,hv'.mono (by linarith only [hr,Real.sqrt_nonneg t]),hh,hv''.trans_eq (by ring)⟩

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
