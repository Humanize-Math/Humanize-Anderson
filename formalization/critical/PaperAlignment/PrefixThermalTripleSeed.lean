import PaperAlignment.PrefixThermalPairSeed
import PaperAlignment.PrefixThermalNumbers
import Critical.PairSourceStart

/-! Initial covariance and third cumulant including the full normalized weight. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinTripleSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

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

theorem triple_spread_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.Origin W φ L B → b.p.i.length = N →
      ∀ (r : Track b) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Spread γ (Real.exp x) C (tensor_σ (I := Fin 3) μ₀ (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := tape_sources (L := L) (B := B) W φ m hm
    ζ₀.pos (σₕ)
  let A := max (32*Real.pi) (2*m.separation φ L B)
  refine ⟨tally A H γ 3,pace γ,tally_nonneg hH _ _ _,pace_pos hγ,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hlen
  intro s b ho he r j hj x hx
  subst N
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt b.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : σₕ*(Real.exp x)^2 = σₕ * radiusTime x := by unfold radiusTime; ring
  have ht : 4*(σₕ * radiusTime x) ≤ 1 := by
    have hu := h₂.trans (b.p.r.unit _ hj')
    exact Force.short_unit hu
  exact spread_tape_σ (hs ho hlen r j hj x hx (short_time x) h₀.le h₀.ge ht)
    (field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ (by decide)

theorem triple_height_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l →
      Height (r.logRadius 0) (C*tiny l^1024) (tensor_σ (I := Fin 3) (supply P)
        (r.field 0 (r.logRadius 0)) (r.logRadius 0)) := by
  obtain ⟨C,hC,h⟩ := start_bound φ m J ζ₀.pos hb (by decide : 3 ≤ 3)
  refine ⟨C*(2*Real.pi)^4,by positivity,?_⟩
  filter_upwards [Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*Real.pi)] with l hg h₁ h₂
  intro s v r ha hl z
  subst l
  let i := v.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start v) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(σₕ*(Real.exp (start v))^2) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)) ζ₀.pos.le,ζ₀.bound]
  have hid {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) (U : UnitTorusOperator) (z) :
      physicalHeatSmoothedKernel ht U z = physicalHeatSmoothedKernel hs U z := by subst s; rfl
  have hh := h W v hc hclear hπ ht (hg _ ha.corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))
  have hp : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  rw [tensor_σ,physicalHeatCumulant]
  rw [show r.logRadius 0 = start v from rfl]
  simp_rw [hid (short_time (start v)) (mul_pos ζ₀.pos
    (sq_pos_of_pos (Real.exp_pos (start v)))) (by unfold radiusTime; ring)]
  refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (corridor_tiny ha.corridor) _) hC).trans_eq ?_
  rw [mul_pow,← pow_mul,← mul_assoc]

theorem start_prices_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W φ q m L B J b.p →
      b.p.i.length = N →
        fullCost_σ μ₀ ((full b).field 0 (start b)) (start b) coarseCovarianceOrder ≤ C/N ∧
        fullCost_σ μ₀ ((full b).field 0 (start b)) (start b) tripleOrder ≤ tiny N^1018 := by
  obtain ⟨C,γ,hC,hγ,h⟩ := start_spread_σ W φ m L J hm hb
  obtain ⟨A,hA⟩ := spatial_cost (by positivity : 0 < γ/16)
  have := hA.bound
  have hf : 0 ≤ polyFee γ := by unfold polyFee; positivity
  obtain ⟨D,κ,hD,hκ,hd⟩ := triple_spread_σ W φ m (L+1) B hm
  obtain ⟨H,hH,hh⟩ := triple_height_σ W φ m L J hb
  refine ⟨polyFee γ*C*(2*Real.pi)^2*(1+A)^7,by positivity,?_⟩
  filter_upwards [h,hd,hh,weighted_eventually hD hH hκ
    (by decide : 2 ≤ 3) (by decide) (by decide : 1018+2 ≤ 1024) (by decide)] with N hp hd hh ht
  intro s b ha he
  subst N
  constructor
  · have hg : 0 < coupling b.p.i.strength b.p.i.ε :=
      div_pos b.p.i.coupling_pos (Real.sqrt_pos.mpr b.p.i.length_pos)
    refine (spread_relative (hp ha rfl) hγ (by positivity) (by decide) (by decide)
      coarseCovarianceOrder hA).trans ?_
    have h₁ := pow_le_pow_left₀ hg.le (corridor_tiny ha.corridor) 2
    rw [mul_pow,← pow_mul,show (256*2:ℕ) = 512 from rfl,tiny_512 b.p.i.length_pos] at h₁
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hC) hf) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv]
    ring
  · exact ht (hd ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
      (hh (full b) ha rfl) tripleOrder


end Critical.Shield.Method
