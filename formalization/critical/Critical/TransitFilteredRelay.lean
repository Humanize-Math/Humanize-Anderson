import Critical.TransitFilteredLocal
import Critical.TransitSparseDense
import Critical.TransitSparseTransfer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredRelayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Room
open Trajectory (direction)
variable [StandardBorelSpace Ω] [Nonempty Ω]

def BoundaryRelay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C c A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
    (p : s.Shot y) (h : s.Room w), -A/100 ≤ y → y ≤ -β*A → w ∈ Plate β J A →
    s.BeforeShot w y (2*R) →
    (∀ᶠ u in 𝓝 w, s.Room u) →
    (∀ l < s.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1)) →
    ∀ {x : ℝ} (r : s.Shot x) {D : ℝ}, -A/88 ≤ x → x ≤ -A/90 → 0 ≤ D →
    Real.exp (A/8)*D+Real.exp (-A/7) ≤ Real.exp (-A/9) →
    ∀ {Γ I : Type} [MeasurableSpace Γ] (u : h.RawMotion (s.grid.firstFace y) Γ I),
    (∀ l ∈ Finset.Ico (s.grid.firstFace x) (s.grid.firstFace y), u.off (l+1)) →
    ∀ (v : State) (U : ℕ → (ℕ → Ω) → UnitTorusOperator),
    (∀ j, u.response j =ᵐ[ν₀] U j) →
    Principal r h (direction v) (velocity h (direction v) U) D →
    D ≤ C*Real.exp (-6*A/25) →
    FilteredCost ((ν₀).restrict (h.safe (s.grid.firstFace x)))
      (warm_pos (h.contact r.bound r.arc).positive)
      (fun z => sandwich (h.contact r.bound r.arc) z (direction v).2.1
        (velocity h (direction v) U (s.grid.firstFace x) z)) (Real.exp (c*A))
      (D/(h.contact r.bound r.arc).S^3) →
    BoundaryMarks p r h (direction v) (velocity h (direction v) U) →
    p.StripMotions h v (Rate (direction v) A (Real.exp (-A/9)) y)

theorem boundary_relay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C c : ℝ)
    {R : ℝ} (hJ : 0 < J) (hR : 0 < R) (hP : Padded W φ m B J (2*(2*R))) :
    ∀ᶠ A in atTop, BoundaryRelay W φ m B J R C c A := by
  obtain ⟨d₀,hd₀,hp⟩ := padded_full hJ (by positivity : 0 < 2*R) hP
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [RawMotion.transport W φ m B, RawMotion.window_response W φ m B,
    eventually_ge_atTop (transportStart β),absorb q.setup.loss.K q.beta,scalar_setup q,
    clearance C c,hp,canPay q.beta hd₀,enough m,eventually_ge_atTop (40000:ℝ),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with A hT hL hA ha hR hc hp hpay hfees hlarge hε
  intro s w y p h hy hy' hw hz hu he x r D hx hx' hd hD Γ I _ d hoff v U hU h₁ hbound hF hE
  have h₀ : h.data.i.ε * φ.radius < 1/2 := by
    rw [Room.data,record_scale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hw.1)) φ.radius_nonneg) hε
  obtain ⟨h₂,h₃⟩ := hT h p h₀ d
  have hy₀ : -A ≤ y := by linarith only [s.pos,hy]
  refine ⟨_,h₃.annular hA hy₀,h₂.thermal hA hy₀,?_⟩
  have h₄ := (hL h hu h₀ d).carry p.bound hoff (direction v)
  have h₅ := Propagates.along h h₄
  have h₆ := ae_all_iff.mpr hU
  have h₇ := ha hy' ((Nat.cast_le.mpr ((Nat.sub_le _ (s.grid.firstFace x)).trans p.bound)).trans s.grid.count) hD
    (direction v)
  have hm := p.terminal_meas h hu (direction v) (d.strong p.bound)
  have heq : p.terminal h (direction v) (p.shiftedJet h (direction v) (d.response (s.grid.firstFace y)))
      =ᵐ[(ν₀).restrict (h.safe (s.grid.firstFace y))]
      fun z => sandwich (h.contact p.bound p.arc) z (direction v).2.1
        (velocity h (direction v) U (s.grid.firstFace y) z) := by
    filter_upwards [ae_restrict_of_ae (hU (s.grid.firstFace y))] with z hz
    simp only [terminal,shiftedJet,velocity,hz]
  have hlocal := filtered_local p r h hd hR.1 hlarge hx hx' hy (by linarith only [hy',mul_pos q.beta s.pos])
    h₇ he h₁ hc hbound hF hpay (hfees _) (hp p h hw hy hz hu) hE (hm.congr heq)
  have hf : ∀ᵐ z ∂((ν₀).restrict (h.safe (s.grid.firstFace y))),
      h.Follows z (direction v) (fun k => velocity h (direction v) U k z)
        (s.grid.firstFace x) (s.grid.firstFace y) := by
    filter_upwards [h₅,ae_restrict_of_ae h₆] with z hz hz'
    have eq : combined h (direction v) d.response z =
        fun k => velocity h (direction v) U k z := by
      funext k
      unfold combined velocity
      rw [hz' k]
    rw [← eq]
    exact hz
  intro g hg hg₀ L hl hl'
  obtain ⟨h₈,h₉⟩ := hlocal hf g hg hg₀ hl hl'
  have heq' := Filter.EventuallyEq.fun_comp heq (sizeKernel (h.contact p.bound p.arc))
  have heq' := Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f:=g)) heq'
  exact ⟨h₈.congr heq'.symm,(integral_congr_ae heq').trans_le h₉⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
