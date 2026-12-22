import PaperAlignment.PrefixLogSeed

/-! Integrated estimate for the mean on a partially completed interval.
The bound at the initial scale and all changes are included. -/
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance logMeanPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean



theorem log_mean_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ᶠ l in atTop,
      ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l →
      ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)), r.Peel f z₁ K c y →
      ∀ F : ℝ → ℝ, ContinuousOn F (Icc (r.logRadius 0) y) → r.MajorizesMean y F →
        Mean.price (supply P) (r.field r.k y) y ≤ LogBound.firstRate l + C*∫ t in Ioc (r.logRadius 0) y, F t := by
  obtain ⟨C,hC,h⟩ := mean_sum
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m (L+1) B hf hu hc
  obtain ⟨D,T,A,κ,γ,_,hT,_,hκ,_,h₁⟩ :=
    slot_prices W φ m (L+1) B hm ht (half_pos hc) (by decide : 0 < 1) (by decide)
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨K,C,hK,hC,?_⟩
  filter_upwards [hs,h₁,log_mean_seed (D := D) (A := A) (γ := γ) hT hκ W φ m L B J hmv,
    jump_costs (D := D) (A := A) (γ := γ) hT hκ W φ m (L+1) B hmv,
    log_count q.setup.loss.K,he.eventually (eventually_ge_atTop (2*Real.pi))]
    with l hs hslot hseed hjump hcount hπ
  intro s v r ho hl y hy hp F hF hd
  subst l
  have ha := ho.origin
  have hw := hslot r ha rfl y (hs r ha rfl y hp)
  have hj := hjump r ha rfl y hy.1 hw
  have hi := hseed r ho rfl y ((r.mean_start_le le_rfl).trans hy.1) hw
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ha.start.low q.setup.loss.pos.le))
  obtain ⟨hr,hπ'⟩ := r.small_radii ha hπ le_rfl hy
  exact (h r ha hmv hr hπ' hj F hF hd le_rfl hy le_rfl).trans
    (add_le_add ((add_le_add hi le_rfl).trans (hcount hk)) le_rfl)

end Critical.Shield.Alarm.OffBall.Source.Scan.Track


/-! Transfer the bound to the original mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance logMeanCourseFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}



def LogSmoothBound (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x C : ℝ) : Prop :=
  value a P j x ≤ tiny a.i.length^249 ∧
  ∀ F : ℝ → ℝ, ContinuousOn F (Icc (a.r.logPoint 0) x) →
    (∀ i ≤ j, ∀ t ∈ a.r.arc i, t < x →
      weight a P i t + (level a P i t ^ 2 + level a P i t * value a P i t +
        (Real.exp t/Real.exp x)^2 * value a P i t ^ 2) ≤ F t) →
    value a P j x ≤ Force.Mean.LogBound.firstRate a.i.length + C * ∫ t in Ioc (a.r.logPoint 0) x, F t

theorem log_smooth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) (he : e.z ≤ 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, ∀ t ∈ a.r.arc j,
      priorSafe a P j → MeanUpTo a P j t K e → LogSmoothBound a P j t C := by
  obtain ⟨K,C,hK,hC,h⟩ := Track.log_mean_prefix W φ m L B J hm hmv e.strength e.top he e.rate
  obtain ⟨M,_,hh⟩ := Track.mean_crude W φ m (L+1) B hm hmv e.strength e.top he e.rate
  refine ⟨max K M,C,lt_max_of_lt_left hK,hC,?_⟩
  filter_upwards [h,hh] with N h₁ h₂
  intro a ha hr j hj t ht hp hl
  subst N
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hx := full_arc (b := b) le_rfl ht
  have he : courseField a j t = (full b).field j t := track_field (full b) hr.origin le_rfl hx
  have ho : a.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  constructor
  · rw [value,he]
    exact h₂ (full b) hr.origin rfl t hx (MeanUpTo.advance (b := b) hr.origin
      (hl.mono (le_max_right K M)))
  intro F hc hf
  rw [ho] at hc
  rw [value,he,ho]
  refine h₁ (full b) hr rfl t hx (MeanUpTo.advance (b := b) hr.origin
    (hl.mono (le_max_left K M))) F hc ?_
  intro i hi y hy hyt
  have hy' := Ioo_subset_Icc_self hy
  have hu := hf i hi y (scan_arc (b := b) hi hy') hyt
  have hw : courseField a i y = (full b).field i y := track_field (full b) hr.origin hi hy'
  simp only [weight,value,level,hw] at hu
  exact hu

end MeanPath
end Critical.Shield.Method
