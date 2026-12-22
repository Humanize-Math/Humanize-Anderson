import Critical.ClockCutAllowance

/-! Only the timing of the trimmed observation interval remains as input. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix





def ArcSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0)

theorem PeelControl.arc_sources (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        p.ω ≤ 1 → capAmount rates φ β J ≤ C/2*p.ω → ArcSources p → PacketSources p := by
  obtain ⟨C₀,D₀,hC,hD,hactual⟩ := Angular.observed_circuit (scope:=scope) h hb d
  let A := C₀+651*q.setup.loss.K
  have hk := q.setup.loss.pos
  have hA : 0 ≤ A := by unfold A;positivity
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hactual.and
    ((tiny_margins (1000000000*A)).and (tiny_margins (1000000000*D₀))))
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hs.eventually (eventually_ge_atTop (2*Real.pi)))
  filter_upwards [h.profile_uniform (scope:=scope) hb d,hc,eventually_ge_atTop X,
    eventually_ge_atTop Y,eventually_ge_atTop (1:ℝ)] with N hp hc hX' hY' hN
  intro b hl hv C D K δ G r p ha hs hG hω hcap hf
  obtain ⟨z,hz,hz'⟩ := Angular.coordinates _ ha hs hG
  obtain ⟨h₀,h₁,h₂⟩ := hX _ (hX'.trans hl)
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hN)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2) p.rate)
  have hunit : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hrun := h₀ b rfl hv r z hz' (hz.symm ▸ hG) (hz.symm ▸ hjac)
  rw [hz] at hrun
  have ho := hv.1.origin
  have hn : (r.k:ℝ) ≤ q.setup.loss.K*b.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans b.inside.le)).trans
      (b.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  refine ⟨hf.1,hf.2,?_⟩
  intro j hj t ht _ k l
  have hx := Ioo_subset_Icc_self ht
  have ht' := Real.exp_le_one_iff.mp (r.small_radii ho (hY _ (hY'.trans hl)) hj hx).1
  have hm := hrun.bound k l hj hx
  rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hx,
    FourPoint.error_eq (r.inputs ho hj hx) ht'] at hm
  exact hm.trans ((FourPoint.envelope_mono (Angular.packet_switch (hN.trans hl) hn hk.le)
    le_rfl _ _).trans (Angular.packet_fit hN hl hc hA hD h₁ h₂ p.rate hω p.unit hunit
    ((r.before hj).trans hx.1) he (hp b hl hv r j hj t hx).1))

end Critical.Shield.Method

