import Critical.TransitSparseRecover

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseForwardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room Spatial

theorem pulse_unscale {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (ht : σ = Real.exp y^2)
    (x : UnitTorus) (T : UnitTorusOperator) : ∀ᵐ u ∂(volume : Measure UnitTorus),
    ‖T (heatAtom y x) u‖ = Real.exp y^2*‖T (physicalHeatVector (warm_pos hσ) x) u‖ := by
  subst σ
  rw [heatAtom,map_smul]
  filter_upwards [Lp.coeFn_smul ((Real.exp y ^ 2 : ℝ):ℂ)
    (T (physicalHeatVector (Force.peeling y) x))] with u hu
  rw [hu,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]


theorem unscale_le {b d f c t : ℝ} (ht : 0 < t) (hd : t^2 ≤ 2*b)
    (hf : 0 ≤ f) (hc : 0 ≤ c) (h : t^2*d ≤ t^4/2*f*c) : d ≤ b*f*c := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  refine h.trans ?_
  calc
    _ = t^2*(t^2/2*f*c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hd] : t^2/2 ≤ b) hf) hc) (sq_nonneg _)

def Forward (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  ∃ f : Pulse (Seed.product P) (h.safe (j₀)) 32 (allowance β A), ∀ z,
    f.dominates (region s l i) (a₀).base z (fun x =>
      blur s l ((a₀).G z (physicalHeatVector (warm_pos (a₀).positive) x)))

theorem forward_full {c : ℝ} (hy : y ≤ 0) (hd : ActualPulse p h c) (hc : CanPay β c A)
    (l : ℕ) (hl : l < j₀) (hL : Real.exp (-A/30) ≤ s.grid.t (l+1))
    (i : Fin (s.grid.tiles l).n) : Forward p h l i := by
  obtain ⟨E,hE,he,hf⟩ := hd
  let b := (s.grid.tiles l).center i
  obtain ⟨f,hm⟩ := hc (Seed.product P) (h.safe (j₀)) hE he (Real.exp_pos y) b
  refine ⟨f,?_⟩
  have ht : (a₀).S = (Real.exp y)^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb : (Real.exp y)^2 ≤ 2*(a₀).base := ht.ge.trans
    (base_bound (a₀) (ht.le.trans (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hy))))
  have hn : Real.sqrt (s.grid.t (l+1)) ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(s.grid.increasing hl p.bound).trans
      ((s.grid.onArc p.bound p.arc).before.trans_eq ht)⟩
  intro z
  refine .of_forall fun x => ?_
  filter_upwards [ae_restrict_mem (measurable_region s l i),
    ae_restrict_of_ae (hf z l hl hL x b),
    ae_restrict_of_ae (pulse_unscale (a₀).positive ht x (blur s l * (a₀).G z))] with u hu hh hu'
  have hu₁ : dist u b ≤ Real.exp y := by
    unfold b
    rw [← show (s.grid.tiles l).label u = i from hu]
    exact ((s.grid.tiles l).near _).trans hn
  refine unscale_le (Real.exp_pos _) hb (f.nonneg x) (f.sign z x u) ?_
  rw [← hm z x u]
  exact hu'.ge.trans (hh hu₁)

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
