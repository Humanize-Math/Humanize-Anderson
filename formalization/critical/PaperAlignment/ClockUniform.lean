import Critical.LoopReading
import Critical.StripPaired

/-! Proposition clock. A uniform estimate for a single endpoint.
The calibration uses the same constant for all choices of physical data.
The additional smooth-extension statement is proved separately. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart FixedMass TwoLoop Body Modes
open scoped FixedMass Topology ContDiff
set_option maxHeartbeats 350000
variable {x : Body} {L N β J K δ B : ℝ} {e : Endpoint} {φ : UnitTorusMollifier}

def clockError (e : Endpoint) (x : Body) (L c : ℝ) :=
  couplingClock (e.run.value e.run.n) - Real.log (1 / Real.exp (e.run.time e.run.n)) -
    (couplingClock (Body.clock x) - L + c)

theorem Calibrate.single (h : Calibrate φ B N K δ)
    (hK : 1 ≤ K) (hr : RangeOK K (max K 128) N δ)
    (hl : N ≤ L) (hu : L ≤ 4*N) (hb : β ≤ 1) (hx : Body.Safe β J L x)
    (he : Body.AtPoint e L x) (hw : LowerReading φ e x K N δ) :
    |clockError e x L (5/8-B)| ≤ Endpoint.charge (max K 128) * N^(-δ) := by
  have hm := h hl hb hx he hw
  have ht : Body.AtPoint (e.adjust B) L x := ⟨he.length,he.clock,he.variance⟩
  obtain ⟨z,hz,hf,hd,ha,hc⟩ :=
    ht.price hx hb hl hu hm hK (le_max_left _ _) (le_max_right _ _) hr
  have h₁ := z.initial.trans hc
  change z.run = e.run at hf
  change z.D = e.D at hd
  change z.A = e.D*B at ha
  rw [Endpoint.finite,finitePart,ha,hd,mul_div_cancel_left₀ _ e.hD.ne',hf,hz] at h₁
  rw [clockError,one_div,Real.log_inv,Real.log_exp,sub_neg_eq_add]
  exact h₁

theorem clock_uniform (φ : UnitTorusMollifier) :
    ∃ b K₀ : ℝ, ∀ K ≥ K₀, ∀ δ ∈ Ioc (0:ℝ) (1/100),
      ∀ᶠ N in atTop, ∀ {L β J : ℝ} {x : Body} {e : Endpoint},
        N ≤ L → L ≤ 4*N → β ≤ 1 → Body.Safe β J L x → Body.AtPoint e L x →
        LowerReading φ e x K N δ →
        |clockError e x L b| ≤ Endpoint.charge (max K 128) * N^(-δ) := by
  obtain ⟨B,M,hm⟩ := finite_readings φ
  refine ⟨5/8-B,max M 1,?_⟩
  intro K hk δ hδ
  obtain ⟨hmk,hk₁⟩ := max_le_iff.mp hk
  filter_upwards [hm, RangeOK.eventually hk₁ (le_max_left K 128) hδ.1
    (by linarith only [hδ.2])] with N hn hr
  intro L β J x e
  exact Calibrate.single (hn K hmk δ hδ) hk₁ hr

end Critical.Trajectory
