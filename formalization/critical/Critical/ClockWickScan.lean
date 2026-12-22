import Critical.ClockWickCosts

/-! Along a genuine path all smooth moment bounds reduce to the individual contractions. -/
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


theorem real_field (h : b.p.Origin W φ L B) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Force.Mean.Preserves (r.field j t) := by
  intro z
  let e := Classical.choice (r.exists_field h.regular hj ht z)
  have hi (u) : unitTorusL2Conjugation (e.R u) = e.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨e.R u,e.eqn.inDomain _⟩
    have hc := e.eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (sq_pos_of_pos (Real.exp_pos t)),show Local.op b.p.a ((b.p.pre j).A z) ((Real.exp t)^2) l = u from
      e.eqn.apply_inverse _] at hc
    exact hc.symm
  have hk (f) : unitTorusL2Conjugation ((b.p.pre j).V z f) =
      (b.p.pre j).V z (unitTorusL2Conjugation f) := h.real _ _ _
  have hf (f) : unitTorusL2Conjugation (r.field j t z f) =
      r.field j t z (unitTorusL2Conjugation f) := by
    have he := r.field_eq j t z
    rw [min_eq_left hj] at he
    rw [he e]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mul_apply,map_neg,map_add,hk,hi]
  exact hf

def pairPrice (N C ω l u t : ℝ) :=
  C/1600/32 * Stable.weight (1/(N^(1/16:ℝ))^23) ω l u t

def thirdPrice (N C ω l u t : ℝ) :=
  C/40/32 * Stable.weight (modeFloor N) ω l u t

def WickSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    Contributions r G j t (pairPrice N C p.ω p.l p.u t) (thirdPrice N C p.ω p.l p.u t)

theorem PeelControl.wick_velocities (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        WickSources p → Velocities p := by
  filter_upwards [h.profile_uniform (scope:=scope) hb d, eventually_gt_atTop (0:ℝ)] with N hp hN
  intro b hl hv C D K δ G r p hf
  have he := hv.1.origin
  have hvalid : ∀ j ≤ r.k, Valid r j := by
    intro j hj
    obtain ⟨Q,hQ,hk,ha⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  refine ⟨hf.1,hf.2.1,?_⟩
  intro k
  have hh (j) (hj : j ≤ r.k) (t) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (hu : t < p.u) :=
    (hf.2.2 _ hj t ht hu).bound (real_field he hj (Ioo_subset_Icc_self ht))
      (r.inputs he hj (Ioo_subset_Icc_self ht)) (r.stationary he d.moving hj (Ioo_subset_Icc_self ht))
      (hvalid _ hj) ht (lt_of_lt_of_le (by have := hN.trans_le hl; positivity)
        (hp b hl hv r j hj t (Ioo_subset_Icc_self ht)).1) k
  have hr t : 4*pairPrice N C p.ω p.l p.u t =
      C/1600/8*Stable.weight (1/(N^(1/16:ℝ))^23) p.ω p.l p.u t := by unfold pairPrice; ring
  have ht t : 4*thirdPrice N C p.ω p.l p.u t =
      C/40/8*Stable.weight (modeFloor N) p.ω p.l p.u t := by unfold thirdPrice; ring
  exact ⟨fun j hj t hx hu => (hh _ hj t hx hu).1.trans_eq (hr t),
    fun i m j hj t hx hu => ((hh _ hj t hx hu).2.1 i m).trans_eq (hr t),
    fun j hj t hx hu => (hh _ hj t hx hu).2.2.trans_eq (ht t)⟩

theorem PeelControl.wick_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        WickSources p → LocalSources p := by
  filter_upwards [h.velocity_sources (scope:=scope) hb d hδ, h.wick_velocities (scope:=scope) hb d]
    with N hp hj
  intro b hl hu hv C D K G r p hC hk hcap hs hG hf
  exact hp b hl hu hv p hC hk hcap hs hG (hj b hl hv p hf)

end Critical.Shield.Method
