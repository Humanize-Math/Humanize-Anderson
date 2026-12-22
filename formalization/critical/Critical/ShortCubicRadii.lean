import Critical.ShortCubicReal
import Critical.ShortCubicPayment

/-! Quantitative sum of the masked third-order evolution at every
strictly intermediate radius. The coefficient is the actual running
variance and has a positive uniform lower bound. -/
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




open Alarm.Mass.Force.Mean
local notation "K₀" => (|rates.L| *(2*Real.pi)^2)


theorem SurveyRange.third (h : SurveyRange W φ m L B J scope rates e)
    {H : ℝ} (ht : SurveyBounds W φ m (L+1) B scope H) (hB : 0 < B) (d : Family m)
    {t : ℝ} (hd : β < t) (hd' : t < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m,
      a.i.length = N → a.i.length = a.N → scope a → AdmissibleRecord W φ q m L B J a →
      ∀ z : Record.Box, a.a = HeatVectors.a z →
      ∀ k < a.r.k, a.r.t k ≤ Real.exp (-t*N)^2 → Real.exp (-t*N)^2 < a.r.t (k+1) →
        ∃ c : ℝ, (1/2)/N ≤ c ∧ c ≤ K/N ∧
          Force.cost 0 (-t*N) (Ordered.remainder (supply P)
            (courseField a k (-t*N)) (-t*N) z c) ≤ K * N^(-(17/8:ℝ)) := by
  obtain ⟨T,ht'⟩ := ht.trust
  obtain ⟨C,hC,hs⟩ := h.third_track hB d
  let R := q.setup.loss.K
  let K := max (max 1 K₀) (Tree.constant C K₀ R)
  have hk : K₀ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk' : Tree.constant C K₀ R ≤ K := le_max_right _ _
  refine ⟨K,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  filter_upwards [hs,eventually_ge_atTop T,ShortPrefix.deep hd,
    Tree.delay hd',eventually_ge_atTop (1:ℝ)] with N he hT hcut hdelay hN
  intro a ha heq hs hv z hz k hk₀ hl hu
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) scope := ⟨a,hs,a.r.k-1,hi,
    (a.r.tiles _).label 0,fun j hj => (ht' a hs (hT.trans_eq ha.symm) j (hj.trans hi)).safe⟩
  have hv' : Real.exp (-t*N)^2 ≤ v.cut := by
    change _ ≤ (a.i.length^(-20:ℝ) * Real.sqrt (a.r.t (a.r.k-1+1)))^2
    rw [show a.r.k-1+1 = a.r.k by omega,a.r.stop,← heq,ha]
    exact hcut
  obtain ⟨r⟩ := v.retain hv.origin.regular (((a.r.first _ hk₀.le).trans hl).trans hv')
  obtain ⟨hr,hx⟩ := ShortPrefix.contains r hk₀ (Real.exp_pos _) hl hu hv'
  rw [Real.log_exp] at hx
  have htrust : v.Trusted := fun j hj => ht' a hs (hT.trans_eq ha.symm) j (hj.trans hi)
  obtain ⟨hc,hh⟩ := he v ha htrust hv r z hz
  obtain ⟨h₁,h₂⟩ := hc k hr _ hx
  have hN' := zero_lt_one.trans_le hN
  refine ⟨r.profile k (-t*N),h₁,h₂.trans (div_le_div_of_nonneg_right hk hN'.le),?_⟩
  have hclose : Real.exp (r.logRadius 0) ≤ Real.exp (-N) := by
    obtain ⟨_,hb⟩ := hv.origin.born
    have hu := (OffBall.Source.Boot.start_small (v := v) hb).1
    rw [show r.logRadius 0 = OffBall.Source.Boot.start v by
      rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]; rfl]
    rw [← ha,Real.exp_neg,show Real.exp a.i.length = 1/a.i.ε from
      Real.exp_log (one_div_pos.mpr a.i.positive),one_div,inv_inv]
    exact hu
  have hbudget : (r.k:ℝ) ≤ R*N := (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
    (v.p.r.count.trans (mul_le_mul_of_nonneg_left (hv.origin.start.low.trans_eq ha) q.setup.loss.pos.le))
  have hm := hh.right k hr hx
  simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hx] at hm
  have hd₀ := Tree.settled (K := K₀) (by positivity) q.setup.loss.pos.le hC hN
    hbudget (hdelay hclose)
  have hbound := hm.trans hd₀
  have hx' : -t*N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (q.beta.trans hd).le) hN'.le
  have hscalar : Tree.scalar μ₀ (r.field k (-t*N)) = (r.profile k (-t*N):ℂ) :=
    Tree.scalar_eq μ₀ (r.inputs hv.origin hr hx) hx'
  simp only [Tree.delta,hscalar,Tree.main_match] at hbound
  rw [retained_field hv.origin r hr hx,Tree.cost_three]
  exact ((div_le_iff₀ (scaling_pos 3 _)).mpr hbound).trans
    (mul_le_mul_of_nonneg_right hk' (by positivity))

end Critical.Shield.Method
