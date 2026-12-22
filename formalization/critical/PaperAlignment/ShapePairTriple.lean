import Critical.PairSourceStart
import Critical.PairSourceWindow
import PaperAlignment.ShapePairSeed

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance segTripleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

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


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))


theorem segment_triple_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.Origin W (segment φ χ t₀ ht₀) L B → b.p.i.length = N →
      ∀ (r : Track b) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Spread γ (Real.exp x) C (tensor (I := Fin 3) μ₀ (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := segment_tape_sources (L := L) (B := B) W φ χ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨tally A H γ 3,pace γ,tally_nonneg hH _ _ _,pace_pos hγ,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hlen
  intro t₀ ht₀ s b ho he r j hj x hx
  subst N
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt b.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    have hu := h₂.trans (b.p.r.unit _ hj')
    unfold radiusTime
    linarith only [hu]
  exact spread_tape (hs ht₀ ho hlen r j hj x hx (peeling x) h₀.le h₀.ge ht)
    (field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ (by decide)

theorem segment_triple_height (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J v.p → v.p.i.length = l →
      Height (r.logRadius 0) (C*tiny l^1024) (tensor (I := Fin 3) (supply P)
        (r.field 0 (r.logRadius 0)) (r.logRadius 0)) := by
  obtain ⟨C,hC,h⟩ := segment_start_bound φ χ m J (show (0:ℝ) < 1/16 by norm_num) hb (by decide : 3 ≤ 3)
  refine ⟨C*(2*Real.pi)^4,by positivity,?_⟩
  filter_upwards [Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius+3)),eventually_ge_atTop (2*Real.pi)] with l hg h₁ h₂
  intro t₀ ht₀ s v r ha hl z
  subst l
  let i := v.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*((segment φ χ t₀ ht₀).radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*((segment φ χ t₀ ht₀).radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start v) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start v))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hid {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) (U : UnitTorusOperator) (z) :
      physicalHeatSmoothedKernel ht U z = physicalHeatSmoothedKernel hs U z := by subst s; rfl
  have hh := h ht₀ W v hc hclear hπ ht (hg _ ha.corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))
  have hp : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  rw [tensor,physicalHeatCumulant]
  rw [show r.logRadius 0 = start v from rfl]
  simp_rw [hid (peeling (start v)) (mul_pos (show (0:ℝ) < 1/16 by norm_num)
    (sq_pos_of_pos (Real.exp_pos (start v)))) (by unfold radiusTime; ring)]
  refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (corridor_tiny ha.corridor) _) hC).trans_eq ?_
  rw [mul_pow,← pow_mul,← mul_assoc]

theorem segment_start_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J b.p →
      b.p.i.length = N →
        fullCost μ₀ ((full b).field 0 (start b)) (start b) coarseCovarianceOrder ≤ C/N ∧
        fullCost μ₀ ((full b).field 0 (start b)) (start b) tripleOrder ≤ tiny N^1018 := by
  obtain ⟨C,γ,hC,hγ,h⟩ := segment_start_spread W φ χ m L J hm hb
  obtain ⟨A,hA⟩ := spatial_cost (by positivity : 0 < γ/16)
  have := hA.bound
  have hf : 0 ≤ polyFee γ := by unfold polyFee; positivity
  obtain ⟨D,κ,hD,hκ,hd⟩ := segment_triple_spread W φ χ m (L+1) B hm
  obtain ⟨H,hH,hh⟩ := segment_triple_height W φ χ m L J hb
  refine ⟨polyFee γ*C*(2*Real.pi)^2*(1+A)^7,by positivity,?_⟩
  filter_upwards [h,hd,hh,weighted_eventually hD hH hκ
    (by decide : 2 ≤ 3) (by decide) (by decide : 1018+2 ≤ 1024) (by decide)] with N hp hd hh ht
  intro t₀ ht₀ s b ha he
  subst N
  constructor
  · have hg : 0 < coupling b.p.i.strength b.p.i.ε :=
      div_pos b.p.i.coupling_pos (Real.sqrt_pos.mpr b.p.i.length_pos)
    refine (spread_relative (hp ht₀ ha rfl) hγ (by positivity) (by decide) (by decide)
      coarseCovarianceOrder hA).trans ?_
    have h₁ := pow_le_pow_left₀ hg.le (corridor_tiny ha.corridor) 2
    rw [mul_pow,← pow_mul,show (256*2:ℕ) = 512 from rfl,tiny_512 b.p.i.length_pos] at h₁
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hC) hf) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv]
    ring
  · exact ht (hd ht₀ ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
      (hh ht₀ (full b) ha rfl) tripleOrder

end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass InnerProductSpace Topology
local instance segPortFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000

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

theorem segment_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → 1 ≤ v.p.i.length → 2*Real.pi ≤ Real.exp (β/2*v.p.i.length) →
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
  intro t₀ ht₀ s v r ho hn hπ y hy hs U hu hp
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
