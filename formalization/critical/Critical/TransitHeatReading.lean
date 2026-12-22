import Critical.TransitHeatSample
import Critical.TransitCloudVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

namespace Shot.Backheat

theorem Tight.extend {τ R S L M E F : ℝ} {hτ : 0 < τ} {x y : UnitTorus} {f : UnitTorusL2}
    (h : Tight hτ x R M E f) (hr : R + dist x y ≤ S) (hm : M ≤ L) (he : E ≤ F) :
    Tight hτ y S L F f := by
  obtain ⟨u,hu,hu',hv⟩ := h
  refine ⟨u,?_,hu'.trans hm,hv.trans he⟩
  filter_upwards [hu] with z hz
  intro hd
  exact hz (by linarith only [hr,hd,dist_triangle z x y])

theorem single_window {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a b : Contact Y δ) (z : Y)
    {τ M E F H : ℝ} {hτ : 0 < τ}
    (he : a.b.ref.D = b.b.ref.D) {f : UnitTorusL2}
    {c : UnitTorus} {R : ℝ} (hR : 0 < R) (hp : Tight hτ c R M E (returned a b z f)) (hf : ‖a.G z f‖ ≤ F)
    (v : State) (V U : UnitTorusOperator) (hV : ‖(V-U) (a.G z f)‖ ≤ H) :
    let T := sandwich b z v U
    a.base^2 * |(⟪sandwich a z v V f,f⟫_ℂ).re| ≤
      b.base^2 * (Real.sqrt (localEnergy hτ T c R) * M^2 + ‖T‖ * (E*(2*M+E))) + F * H := by
  intro T
  have hr := congrArg norm (restart a b z he v V U f f)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),norm_inner_symm] at hr
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans
    (hr.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hp.bound hp hR T) (sq_nonneg _)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul hf hV
      (norm_nonneg _) ((norm_nonneg _).trans hf))

end Shot.Backheat

namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ
local notation "h₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "h₁₆" => Shot.warm_pos (s.grid.pos (i+1))

/-- The window center can be fixed in advance of the noise sample.
The test center need only lie sufficiently far inside that window. -/
theorem inserted_window {C ε R H P₀ κ E L b K : ℝ} {x y : UnitTorus} {n : ℕ}
    (hc : HeatControl P₀ κ) (hd : 0 ≤ P₀)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hij : i ≤ j) (hR : Real.sqrt t₀ ≤ R) (hb : 0 ≤ b)
    (hl : m.Localized (Real.sqrt t₀) b K) (he : 0 ≤ ε)
    (hv : h.Vacant z x R (t₁/8) i j) (hn : 0 < n)
    (hf : ∀ a, Prefilter (h₈) C 0 ((m.probes (Real.sqrt t₀)).p a x))
    (hr : ∀ a, Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x)
        Set.univ ((m.probes (Real.sqrt t₀)).p a x))
    (hy : 24*R + dist x y ≤ H) (hL : h.compactPrice hj hi C ≤ L)
    (hE : Backheat.total (t₁/16) (4*R) n (h.compactPrice hj hi C) (h.warmLoss hj (i := i) C ε)
      (h.windowLoss hj hi z R P₀ κ ε C b K) ≤ E)
    {M : ℕ → ℝ} (hm : h.ActiveMajor z v V x R i j M)
    (hu : V j-V i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (V l))) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let Y := Real.sqrt (localEnergy (h₁₆) T y H)
    let F := columnSize (c₀) C
    let Δ := t₀*Real.sqrt (ε/γ)
    ‖h.insertedVector hj z v (V j) x‖ ≤ ((d₀).base^2*
      (Y*L^2 + ‖T‖*(E*(2*L+E))) + F*(‖V j-V i‖*Δ + payment s i j M*(F+Δ)))/t₀ := by
  intro T Y F Δ
  have hH : 0 < H := by
    have := (Real.sqrt_pos.mpr (s.grid.pos _)).trans_le hR
    exact lt_of_lt_of_le (by positivity) hy
  have hδ : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.layer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.layer j z v⟫_ℂ :=
    (h.stage j).symmetric (restore W z)
  have heq : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage j).trans (h.kinetic_stage i).symm
  rw [pi_norm_le_iff_of_nonempty]
  intro a
  let f := (m.probes (Real.sqrt t₀)).p a x
  obtain ⟨h₁,h₂⟩ := h.recovered hj hi z hc hd ht hp hij hR hb hl he hv a (hf a) (hr a) hn
  obtain ⟨u,h₃,h₄⟩ := (hr a).approx (s.grid.pos _) hδ he (h.gap hj z) hs (h.face_solve hj z f)
  have hh := h.patch_bound z v V hm h₃ h₂ h₄ hu
  change ‖h.insertedRate hj z v (V j) f‖ ≤ _
  rw [Real.norm_eq_abs,insertedRate,abs_div,abs_of_pos (s.grid.pos _),abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right
    (single_window (c₀) (d₀) z heq hH (h₁.extend hy hL hE) h₂ v.2.1 (V j) (V i) hh)
    (s.grid.pos _).le

end Room

end Gauge
end Critical.Shield.Method.Vary
