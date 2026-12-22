import Critical.AlarmOffDeep
import Critical.AlarmOffPrice
import PaperAlignment.ShapeMasksBoot
import PaperAlignment.ShapeMasksFocus
import PaperAlignment.ShapeSweepClip

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance instDriftInitialLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}

open Method.PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {γ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}


def SegmentClipping (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (H B : ℝ) : Prop :=
  ∃ T : ℝ, ∀ i : Cutoff, T ≤ i.length → i.strength ≤ 2*Real.pi →
    ∀ {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1),
    (supply P).real (changed (segment φ ψ t ht) (Seed.copy W 0) B i) ≤ Real.exp (-(H+1)*i.length)

theorem segment_clipping (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (hH : 0 ≤ H) : ∀ᶠ B in atTop, SegmentClipping W φ ψ H B :=
  Seed.segment_rare φ ψ (Seed.copy W 0) (show 0 < H + 1 by linarith)

theorem vary_shrink_deep (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (h : ∀ n, Shrink W (χ n) (v n) (A n) (κ n)) :
    Tendsto (fun n => (v n).j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let G := Real.sqrt ((1+q.setup.g)^(K+1))
  have hg : 0 < G := Real.sqrt_pos.mpr (pow_pos (add_pos zero_lt_one q.setup.ratio) _)
  filter_upwards [hk.eventually (gt_mem_nhds (div_pos (mollifier_positive φ) hg))]
    with n hn
  by_contra! hK
  let i := (v n).p.i
  have hm : micro L B i ≤ i.ε^2 := by
    have hu := Nat.lt_floor_add_one i.length
    have hl := (ho n).start.hl
    have hb := (ho n).start.hb
    have he : Real.exp (-2*i.length) = i.ε^2 := by
      rw [neg_mul,Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
    unfold micro
    exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans_eq he)
  have ht := (Direct.few_steps (ho n) hK.le).trans (mul_le_mul_of_nonneg_left hm
    (pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _))
  have hr : (v n).radius ≤ G*i.ε := by
    unfold G
    rw [← Real.sqrt_sq i.positive.le,← Real.sqrt_mul (pow_nonneg
      (add_pos zero_lt_one q.setup.ratio).le _)]
    exact Real.sqrt_le_sqrt ht
  obtain ⟨l,_,_,R,hR,he,_⟩ := h n
  have hd : i.ε*(χ n).radius ≤ κ n*(v n).radius :=
    (le_max_left _ _).trans ((le_add_of_nonneg_left hR.le).trans he)
  have hd : i.ε*φ.radius ≤ κ n*(v n).radius := by
    obtain ⟨t,ht,heq⟩ := hχ n
    rw [heq] at hd
    exact (mul_le_mul_of_nonneg_left (le_max_left φ.radius ψ.radius) i.positive.le).trans hd
  have hp := mul_pos i.positive (mollifier_positive φ)
  have hh : 0 < κ n := pos_of_mul_pos_left (hp.trans_le hd) (v n).radius_pos.le
  exact not_lt_of_ge (hd.trans (mul_le_mul_of_nonneg_left hr hh.le))
    (by rw [← mul_assoc,mul_comm (i.ε)]; exact
      mul_lt_mul_of_pos_right ((lt_div_iff₀ hg).mp hn) i.positive)

theorem SegmentClipping.cheap (hχ : OnSegment χ φ ψ) (hc : SegmentClipping W φ ψ H B) (hl : Tendsto (Alarm.length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B) :
    Cheap (supply P) (Alarm.length v) H (fun n => changed (χ n) (Seed.copy W 0) B (v n).p.i) := by
  obtain ⟨T,ht⟩ := hc
  have h₂ : Tendsto (fun n => coefficient (a.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hu : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hu.tendsto _).comp a.near).const_mul (2*Real.pi^2))
  refine ⟨H+1,by linarith,?_⟩
  filter_upwards [hl.eventually (eventually_ge_atTop T),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn ha
  obtain ⟨t,ht',heq⟩ := hχ n
  rw [heq]
  exact ht _ hn (Visit.Retained.strength_bound (hr n) (le_of_lt ha) (a.clock n)) ht'

theorem Occupied.vary_focused (hχ : OnSegment χ φ ψ) (h : Occupied (supply P) (Alarm.length v) γ H A E)
    (hH : 0 ≤ H) (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hs : ∀ n, (v n).Trusted) (hc : SegmentClipping W φ ψ H B) (hp : m.Profiles)
    {X : ℕ → Space Ω → ℕ → ℝ} (hx : Exterior (supply P) (Alarm.length v) H A X)
    (F : ℕ → EuclideanRealL2) {bad : ℕ → ℕ → Set (Space Ω)}
    (hb : ∀ k, Cheap (supply P) (Alarm.length v) H (bad k)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω),
      Along F X bad ρ ω 0 ∧ VaryFocus hr ρ ω ∧ ∀ n, ω n ∈ E (ρ n) := by
  obtain ⟨K,hK,y,hy⟩ := vary_few W φ ψ hχ hp h.length hr hs (H+1)
  let f (p : ℕ × ℕ) := if p.1 = 0 then bad p.2 else if p.1 = 1 then
    fun n => changed (χ n) (Seed.copy W 0) B (v n).p.i else y.bad p.2
  have hh (j : ℕ) : Cheap (supply P) (Alarm.length v) H (f (Nat.unpair j)) := by
    unfold f
    split
    · exact hb _
    split
    · exact hc.cheap hχ h.length a hr
    obtain ⟨b,hb',ht⟩ := y.negligible (Nat.unpair j).2
    refine ⟨b,lt_trans (by unfold rate; linarith only [hH]) hb',?_⟩
    filter_upwards [ht] with n hn
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  obtain ⟨ρ,ω,ha,he⟩ := h.along hx F hh
  have hav (i j : ℕ) : ∀ᶠ n in atTop, ω n ∉ f (i,j) (ρ n) := by
    simpa only [Nat.unpair_pair] using ha.avoid (Nat.pair i j)
  refine ⟨ρ,ω,⟨ha.mono,ha.size,ha.limit,fun j => hav 0 j⟩,⟨hav 1 0,K,hK,?_⟩,he⟩
  intro d
  have hv : ∀ᶠ n in atTop, ω n ∉ y.bad d (ρ n) := hav 2 d
  filter_upwards [hv] with n hn
  rw [hy] at hn
  exact fun j hj => le_of_not_gt fun hu => hn ⟨j,hj,hu⟩


theorem SegmentClipping.paid (hχ : OnSegment χ φ ψ) (hc : SegmentClipping W φ ψ H B) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    {X : ℕ → Space Ω → ℝ}
    (h : ∀ n z, z ∉ changed (χ n) (Seed.copy W 0) B (v n).p.i → X n z = 0) :
    Alarm.Paid v (ticket H) X (fun _ => 0) := by
  obtain ⟨p,hp,he⟩ := hc.cheap hχ hl a hr
  refine ⟨fun _ => 0,tendsto_const_nhds,p,(ticket_eq _).trans_lt hp,?_⟩
  filter_upwards [he] with n hn
  have hsub : {z | 0 + 0 < ‖X n z‖} ⊆ changed (χ n) (Seed.copy W 0) B (v n).p.i := by
    intro z hz
    by_contra ht
    change 0+0 < ‖X n z‖ at hz
    simp [h n z ht] at hz
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hn)

namespace Source.Boot
open Scan

theorem vary_initial_ticket (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hmic : ∀ n, (v n).site.microscopic)
    (t : Timing v) (b : Alarm.Schedule v) (hα : 1/8 ≤ b.α)
    (hc : SegmentClipping W φ ψ H B) (a : Reference v) (hM : 0 ≤ M) (hs : VarySize W χ L B M v) :
    VaryInitialPrice W χ v (ticket H) b.a b.pos := by
  refine Eventually.of_forall fun j R Q i k => ?_
  let X (n) := centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  let Y (n) := Scan.initial W (χ n) b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hx : Alarm.Paid v (ticket H) X (fun _ => 0) := Boot.vary_centered_price hχ h hl hb hor hlen
    hmv hM hs _ hmic t b hα j R Q i k
  have hy : Alarm.Paid v (ticket H) (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine hc.paid hχ hlen a hor (fun n z hz => sub_eq_zero.mpr ?_)
    obtain ⟨_,h₀⟩ := (hor n).born
    exact initial_eq b.pos h₀ j _ _ z hz
  exact paid_sum (Z := Y) hlen hx hy (Eventually.of_forall fun n z => by ring)

end Source.Boot
end Critical.Shield.Alarm.OffBall
end
