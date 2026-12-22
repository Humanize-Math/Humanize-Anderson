import Critical.ClockBinaryMesh

/-! Common microscopic bounds for the two normalized covariance channels. -/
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


open TwoLoop.Physical.Backward

theorem PeelControl.binary_birth (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) →
        ∀ k, let t := r.logRadius 0
         |Stable.pairValue r G k 0 t| ≤ C/256000/2 * Stable.weight (modeFloor N) p.ω p.l p.u t ∧
         |Diagonal.along r G k 0 t| ≤ C/256000/2 * Stable.weight (modeFloor N) p.ω p.l p.u t := by
  obtain ⟨A,hA,hp⟩ := birth_pair (scope:=scope) W φ m L J d hb
  obtain ⟨X,hX⟩ := eventually_atTop.mp hp
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop X,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (512000*(42+2*A)))]
      with N hp hr hN hX' hsize
  change 512000*(42+2*A) ≤ N^δ at hsize
  obtain ⟨c,hc,hn,_,hd⟩ := hp
  intro b hl hu hv C D K G r p hC hk hcap hs hG hf k t
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc' : 8 ≤ C := by linarith only [hC]
  have hc₀ : 1 ≤ c := by linarith only [hc]
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hjac' : Real.sqrt G.det ≤ 2 := by linarith only [hg]
  have hj := Nat.zero_le r.k
  have hx : t ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) := left_mem_Icc.mpr (r.ordered _ hj)
  have ht := (OffBall.Source.interval m r hj hx).2.trans
    (b.p.r.unit _ ((hj.trans r.prior).trans_lt b.inside))
  have hD : ∀ i j, |TwoLoop.Physical.shift r 0 t i j| ≤ 2 := by
    intro i j
    refine (shift_size (even_mode he hj hx) (hd b hl hv r 0 hj t hx) i j).trans ?_
    exact div_le_self (by norm_num) (one_le_pow₀ hc₀)
  obtain ⟨hy,hy'⟩ := hr b hl hv r _ hj t hx
  have hN' := zero_lt_one.trans_le hN
  obtain ⟨hb₀,hb₁,hb₂⟩ := running_bounds hN' hl hu hc' hk hjac hjac' hy hy'
  have hb' := power_ranges hc₀ hn (control_power p.ctrl p.unit p.reserve hc₀ hn) hb₁ hb₂
  have hb'' : |TwoLoop.Physical.B r 0 G t| ≤ 2 := by
    rw [TwoLoop.Physical.B,abs_of_pos hb₀]
    exact hb'.1.trans ((div_le_self (by norm_num) (one_le_pow₀ hc₀)).trans one_le_two)
  have hM := hN'.trans_le hl
  have hi := r.inputs he hj hx
  have hsta := r.stationary he d.moving hj hx
  have ho := hX _ (hX'.trans hl) b rfl hv.1 r
  have h₁ := Diagonal.birth hM p.cube hD hb'' hy hi hsta (real_field he hj hx) ho k
  have h₂ : |Stable.pairValue r G k 0 t| ≤ 42 + 2*A := by
    have hu := (free_bounds p.cube hs hD hb'' t ht k).1
    have hv' : |Character.first μ₀ (r.field 0 t) G t k| ≤ A/b.p.i.length := by
      have hh := ho.first p.cube k
      have hk : 0 ≤ axisValue G k := form_nonneg p.cube _
      have hd : 0 ≤ Stable.damp G k t := (Real.exp_pos _).le
      rw [first_diff hi hsta k (even_covariance he hj hx k),Complex.norm_real,Real.norm_eq_abs] at hh
      rw [Character.first,abs_div,abs_of_pos (Mass.pos _),abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ Stable.damp G k t/(1+axisValue G k)),div_le_iff₀ (Mass.pos _)]
      exact hh.trans_eq (mul_comm _ _)
    have hpos : 0 < r.profile 0 t := lt_of_lt_of_le (by positivity) hy
    rw [pair_formula hpos]
    exact (abs_sub _ _).trans (add_le_add hu (birth_div hM hy hv'))
  have hw : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have he' : N^δ ≤ Real.exp (-p.ω*(t-p.l)) := by
    rw [Real.rpow_def_of_pos hN']
    exact Real.exp_le_exp.mpr (by linarith only [hf,mul_nonneg hδ.le (Real.log_nonneg hN)])
  have he'' := he'.trans (le_mul_of_one_le_left (by positivity) hw)
  have he₀ : 0 ≤ C*modeFloor N := by unfold modeFloor; positivity
  have he₁ : 0 ≤ C*p.ω*Real.exp (-p.ω*(p.u-t)) := by positivity
  have hd : 42 + 2*A ≤ C/256000/2 * Stable.weight (modeFloor N) p.ω p.l p.u t := by
    unfold Stable.weight
    linarith only [he'',he₀,he₁,hsize]
  exact ⟨h₂.trans hd,h₁.trans hd⟩

end Critical.Shield.Method
