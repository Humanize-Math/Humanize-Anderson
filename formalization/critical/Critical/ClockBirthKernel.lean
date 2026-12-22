import Critical.ClockBirthInterpolate
import Critical.PairPrefixStart

/-! Initial pair and cubic bounds with the true powers of the microscopic coupling. -/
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


open OffBall.Source.Boot
variable {N : ℝ}

theorem birth_corridor {i : Cutoff} (h : Record.Corridor N i) :
    (coupling i.strength i.ε)^2 ≤ 64/N := by
  have hn := i.length_pos.trans_eq h.length
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := pow_le_pow_left₀ hg.le (corridor_tiny h) 2
  rw [mul_pow,← pow_mul,show 256*2 = 512 by decide,tiny_512 hn] at he
  rw [div_eq_mul_inv]
  exact he.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [Real.pi_le_four,Real.pi_pos]) (by positivity))

theorem birth_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {scope : Course (Space Ω) m → Prop} (L J : ℝ) (d : Family m) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → AdmissibleRecord W φ q m L B J b.p →
      ∀ r : b.Retained, let x := r.logRadius 0
        Bounds (Force.tensor (I := Fin 2) μ₀ (r.field 0 x) x) x (C/N) := by
  obtain ⟨K,γ,hK,hγ,hp⟩ := start_spread W φ m L J d.profiles hb
  obtain ⟨A,hA⟩ := spatial_cost (by positivity : 0 < γ/2/64/16)
  have hc : 0 ≤ TwoLoop.Physical.Character.fee γ A := fee_nonneg hA.bound
  refine ⟨TwoLoop.Physical.Character.fee γ A*K*64,by positivity,?_⟩
  filter_upwards [hp] with N h
  intro b hN ha r x
  subst N
  have hx : x = start b := by
    unfold x
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rfl
  have he : x ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    left_mem_Icc.mpr (r.ordered _ (Nat.zero_le _))
  have hh : r.field 0 x = (full b).field 0 (start b) := by
    rw [← retained_field ha.origin r (Nat.zero_le _) he]
    rw [hx,track_field (full b) ha.origin (Nat.zero_le _) (start_region b)]
  rw [hh,hx]
  refine ⟨γ,_,A,hγ,by positivity,hA.bound,h ha rfl,hA,?_⟩
  rw [← mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (birth_corridor ha.corridor) (mul_nonneg hc hK)

theorem birth_height (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {scope : Course (Space Ω) m → Prop} (L J : ℝ) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → AdmissibleRecord W φ q m L B J b.p →
      ∀ r : b.Retained, let x := r.logRadius 0
        Height x (C/N^2) (Force.tensor (I := Fin 3) μ₀ (r.field 0 x) x) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨C,hC,h⟩ := start_bound φ m J hα hb (le_refl 3)
  refine ⟨C*64^2,by positivity,?_⟩
  filter_upwards [Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*Real.pi)] with N hg h₁ h₂
  intro b hN ha r x z
  subst N
  let i := b.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*(φ.radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start b) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    change 2*Real.pi ≤ i.length at h₂
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start b))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hr : r.logRadius 0 = start b := by
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rfl
  have hk := pow_le_pow_left₀ (sq_nonneg _) (birth_corridor ha.corridor) 2
  rw [← pow_mul,div_pow] at hk
  unfold x
  rw [seed_identity hc.origin,hr]
  refine (h W b hc hclear hπ ht (hg _ ha.corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hk hC

theorem PeelControl.birth_third (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, let x := r.logRadius 0
        Bounds (Force.tensor (I := Fin 3) μ₀ (r.field 0 x) x) x (C*N^δ/N^2) := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,γ,η,_,hC,_,hγ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 3) (by decide)
  obtain ⟨H,hH,hh⟩ := birth_height (scope := scope) W φ m L J hb
  obtain ⟨K,hK,hi⟩ := interpolate_price (n := 3) hδ hC hH hγ
  refine ⟨K,hK,?_⟩
  filter_upwards [h.slot_windows (scope := scope),hp,hh,eventually_ge_atTop (1:ℝ)]
    with N hs hp hh hn
  intro b hN ho r x
  have ha := ho.1.origin
  have pr := hp r ha hN (hs b hN ho r)
  have he : x ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    left_mem_Icc.mpr (r.ordered _ (Nat.zero_le _))
  exact hi hn (pr.kernel 0 (Nat.zero_le _) x he) (hh b hN ho.1 r)

end Critical.Shield.Method
