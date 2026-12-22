import Critical.MeanGronwall

/-! A strict improvement of the first-order bound at every point
where the preceding estimates have been propagated. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanStrictFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0


def goal (a : Course (Space Ω) m) := (coupling a.i.strength a.i.ε)^(63/32:ℝ)

theorem goal_pos (a : Course (Space Ω) m) : 0 < goal a :=
  Real.rpow_pos_of_pos (div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)) _

theorem goal_small (h : Record.Corridor n₀ a.i) :
    tiny n₀^504 ≤ goal a := by
  let g := coupling a.i.strength a.i.ε
  have hg : 0 < g := div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)
  have he := inv_le_pair h
  rw [← tiny_512 a.i.length_pos] at he
  have hh := Real.rpow_le_rpow (pow_nonneg (tiny_pos a.i.length_pos).le _) he
    (by norm_num : (0:ℝ) ≤ 63/64)
  rw [← Real.rpow_natCast_mul (tiny_pos a.i.length_pos).le,← Real.rpow_natCast_mul hg.le,
    show (512:ℕ)*(63/64:ℝ) = (504:ℕ) by norm_num,
    show (2:ℕ)*(63/64:ℝ) = 63/32 by norm_num,Real.rpow_natCast] at hh
  exact hh

theorem quarter (h : Record.Corridor n₀ a.i) (hs : 2*C*tiny n₀ ≤ 1/2) :
    C * tiny n₀^505 ≤ goal a/4 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (goal_small h) (by norm_num : (0:ℝ) ≤ 4))
  rw [show 505 = 504+1 from rfl,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg (tiny_pos a.i.length_pos).le 504)]

theorem Bounds.total_strict (h : Bounds a P j x C D M) (hx : x ∈ a.r.arc j)
    (hn : 1 ≤ n₀) (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hL : x-t₀ ≤ L*n₀) (hs : 2*C*tiny n₀ ≤ 1/2) (hk : Record.Corridor n₀ a.i)
    (hq : 2*(M+factor C D M L)*tiny n₀ ≤ 1/2)
    (ht : total a P j x ≤ level a P j x + value a P j x) :
    total a P j x ≤ goal a/4 := by
  have hb : level a P j x ≤ M*tiny n₀^505 := by
    refine (h.baseline _ _ (.refl hx)).2.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_small hn) hm
  refine ht.trans ((add_le_add hb (gronwall h hx hn hc hd hm hl hL hs)).trans ?_)
  rw [← add_mul]
  exact quarter hk hq

def During (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) (e : TailRange)
    (K : ℝ) (Test : Course (Space Ω) m → ℕ → ℝ → Prop) : Prop :=
  ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, ∀ x ∈ a.r.arc j,
    nearCap a P (A*(coupling a.i.strength a.i.ε)^2) (coupling a.i.strength a.i.ε) j x →
    priorSafe a P j → MeanUpTo a P j x K e → Test a j x

def Covariance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) (e : TailRange) : Prop :=
  ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧
    During W φ m L B J A e K (fun a i t => PairInput a P i t D)

theorem strict (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (he : e.z ≤ 1)
    (h : Covariance W φ m L B J A e) :
    ∃ K : ℝ, 0 < K ∧ During W φ m L B J A e K (fun a i t => total a P i t ≤ goal a/4) := by
  obtain ⟨K,D,hK,hD,hpair⟩ := h
  obtain ⟨U,C,_,hC,hsm⟩ := smooth W φ m L B J hm hmv he
  let M := capConstant A
  refine ⟨max K U,lt_max_of_lt_left hK,?_⟩
  unfold During at *
  filter_upwards [hpair,hsm,eventually_ge_atTop (1:ℝ),tiny_margins (2*C),
    tiny_margins (2*(M+factor C D M q.setup.loss.K))] with N hf hh hn hs hq
  intro a ha hr j hj x hx hcap hp hu
  subst N
  have safe {l : ℕ} (hl : l ≤ j) : priorSafe a P l := fun i hi => hp _ (hi.trans_le hl)
  have hb : Bounds a P j x C D M := by
    constructor
    · intro l s h
      exact hh a rfl hr l (h.1.trans_lt hj) s h.2.1 (safe h.1)
        ((restrict hu h.1 h.2.2).mono (le_max_right K U))
    · intro l s h
      have hh := facts hr hmv (h.1.trans_lt hj) (safe h.1) h.2.1
      exact ⟨(abs_nonneg _).trans hh.1.ge,cap_bound hr hmv (h.1.trans_lt hj) (safe h.1)
        h.2.1 (earlier hcap h.1 h.2.1 h.2.2)⟩
    · intro l s h
      exact hf a rfl hr l (h.1.trans_lt hj) s h.2.1 (earlier hcap h.1 h.2.1 h.2.2)
        (safe h.1) ((restrict hu h.1 h.2.2).mono (le_max_left K U))
  exact hb.total_strict hx hn hC hD (cap_pos A).le q.setup.loss.pos.le (lifespan hr hj hp hx)
    hs hr.corridor hq (facts hr hmv hj hp hx).2

end MeanPath
end Critical.Shield.Method
