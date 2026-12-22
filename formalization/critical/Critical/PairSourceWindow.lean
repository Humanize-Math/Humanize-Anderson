import Critical.PairSourceTrack
import Critical.PairSourcePayment

/-! First estimate the full covariance and the third cumulant
on all earlier arcs. Then re-evaluate the exact binary source using
the assumed bound on the earlier mean. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairSourceWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}


open Force Force.Mean Force.Mean.PairPath
variable {A R U T : ℝ}

structure Stock (r : Track v) (y A : ℝ) : Prop where
  two : fullCost μ₀ (r.field 0 (r.logRadius 0)) (r.logRadius 0) coarseCovarianceOrder ≤ A/N
  three : fullCost μ₀ (r.field 0 (r.logRadius 0)) (r.logRadius 0) tripleOrder ≤ tiny N^1018
  lower : r.Speed coarseCovarianceOrder y (tiny N^760)
  switches : r.Steps coarseCovarianceOrder (tiny N^1800)
  upper : r.Speed tripleOrder y (tiny N^1018)
  jumps : r.Steps tripleOrder (tiny N^1800)

def Earlier (r : Track v) (y U T R : ℝ) : Prop :=
  ∀ i ≤ r.k, ∀ x ∈ Icc (r.logRadius i) (r.logRadius (i+1)), x ≤ y →
    Mean.price μ₀ (r.field i x) x ≤ U ∧ baseline μ₀ (r.field i x) x ≤ T/N ∧
      loadAt μ₀ (r.field i x) 2 x ≤ R/N

theorem path_count (r : Track v) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    (j:ℝ) ≤ q.setup.loss.K*N :=
  (Nat.cast_le.mpr ((hj.trans r.prior).trans v.inside.le)).trans
    (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))

theorem window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → 1 ≤ v.p.i.length → 2*Real.pi ≤ Real.exp (β/2*v.p.i.length) →
      ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)), r.Stock y A →
      ∀ U : ℝ, 0 ≤ U → r.Earlier y U T R →
      pairCost μ₀ (r.field r.k y) y ≤ D/v.p.i.length*Real.exp (-(y-r.logRadius 0)) +
        D*tiny v.p.i.length^1017 + D/v.p.i.length*U := by
  obtain ⟨C,hC,hc⟩ := decay_rate (n := 2) (Or.inl rfl)
  obtain ⟨E,hE,he⟩ := decay_rate (n := 3) (Or.inr rfl)
  obtain ⟨I,hI,hi⟩ := restore_first
  obtain ⟨J,hJ,hj⟩ := restore_second
  obtain ⟨G,hG,hg⟩ := pair_source
  let L₀ := q.setup.loss.K
  have hL : 0 ≤ L₀ := q.setup.loss.pos.le
  let M₁ := I*T
  let M₂ := C*(A+L₀+1)+J*R
  let M₃ := E*(L₀+2)
  let H := G*(M₃+2*M₁*M₂+2*M₂)
  have h₁ : 0 ≤ M₁ := by unfold M₁; positivity
  have h₂ : 0 ≤ M₂ := by unfold M₂; positivity
  have h₃ : 0 ≤ M₃ := by unfold M₃; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨D,hD,hd⟩ := PairPath.cap hC hA hH hL
  refine ⟨D,hD,?_⟩
  intro s v r ho hn hπ y hy hs U hu hp
  let l := v.p.i.length
  have ht := tiny_pos v.p.i.length_pos
  have hsharp : r.Speed coarseCovarianceOrder y (H*(tiny l^1018+U/l)) := by
    intro i hi' x hx hxy
    have hcount := r.path_count ho hi'
    have hsmall : Real.exp (-(x-r.logRadius 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr
        ((r.mean_start_le hi').trans hx.1)))
    have h₂' : pairCost μ₀ (r.field i x) x ≤ C*(A+L₀+1)/l :=
      (hs.lower.bound hs.switches ho hmv hC hc (pow_nonneg ht.le _) hi' hx hxy).trans
        (rough_two hn hL hcount hC hA (Real.exp_pos _).le hsmall hs.two)
    have h₃' : fullCost μ₀ (r.field i x) x tripleOrder ≤ M₃*tiny l^1018 :=
      (hs.upper.bound hs.jumps ho hmv hE he (pow_nonneg ht.le _) hi' hx hxy).trans
        (rough_three hn hL hcount hE (Real.exp_pos _).le hsmall hs.three)
    have hreg := r.mean_regular ho hmv hi' hx
    obtain ⟨hv,hm,hw⟩ := hp i hi' x hx hxy
    have hnorm₁ : fullCost μ₀ (r.field i x) x physicalMeanEndpointOrder ≤ U+M₁/l := by
      refine (hi hreg.input hreg.field).trans (add_le_add hv ?_)
      exact (mul_le_mul_of_nonneg_left hm hI).trans_eq (by unfold M₁ l; ring)
    have hnorm₂ : fullCost μ₀ (r.field i x) x coarseCovarianceOrder ≤ M₂/l := by
      refine (hj hreg.input hreg.field).trans ((add_le_add h₂'
        (mul_le_mul_of_nonneg_left hw hJ)).trans_eq ?_)
      unfold M₂ l
      ring
    obtain ⟨G',hG',_,ha⟩ := ho.reference i
    obtain ⟨hx',hxπ⟩ := r.small_radii ho hπ hi' hx
    refine (hg hG' ha hx' hxπ hreg.input hreg.real hreg.field).trans ?_
    have hl : 0 < l := v.p.i.length_pos
    refine le_trans ?_ (speed_bound hn hu hG h₁ h₂ h₃)
    exact mul_le_mul_of_nonneg_left (add_le_add h₃'
      (mul_le_mul_of_nonneg_left (mul_le_mul hnorm₁ hnorm₂
        (raw_nonneg (n := 2) _ _) (by positivity)) (by norm_num))) hG
  have hl : 0 < l := v.p.i.length_pos
  have ht' : 0 < tiny l := ht
  exact (hsharp.bound hs.switches ho hmv hC hc (by positivity) le_rfl hy le_rfl).trans
    (hd hn (Real.exp_pos _).le hu hs.two (r.path_count ho le_rfl))


end Critical.Shield.Alarm.OffBall.Source.Scan.Track
