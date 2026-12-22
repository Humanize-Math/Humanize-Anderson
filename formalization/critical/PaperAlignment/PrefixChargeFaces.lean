import PaperAlignment.PrefixChargePost
import PaperAlignment.PrefixChargeUniform

/-! The variance asymptotic on both sides of all changes and at every
deterministic observation radius. The rate is uniform in the whole prefix. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeFacesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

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

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

variable {M : ℝ}

open OffBall.Source

theorem post_variance_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W φ L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      |prefixVariance P a (j+1) X - prefixVariance P a j X| ≤ N⁻¹*tiny N := by
  filter_upwards [post_variance_jump W φ m L B hm] with N hn
  intro a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe

def VarianceOnFaces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k, priorSafe a P j →
    ∀ t ∈ a.r.arc j,
    nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      |N*prefixVariance P a j t - Alarm.variance (prefixCoordinate a t)| < ε

theorem PeelControl.uniform_face_variance (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    VarianceOnFaces W φ m L B J rates := by
  intro ε hε
  have he := half_pos hε
  filter_upwards [h.uniform_arc_variance hu hm hmv hb (ε/2) he,
    post_variance_cost W φ m (L+1) B hm,tiny_zero.eventually (gt_mem_nhds he)]
    with N h₁ h₂ h₃ a ha hr j hj hp t ht hc
  rcases hj.eq_or_lt with hj|hj
  · subst j
    rw [a.r.last_arc,Set.mem_singleton_iff] at ht
    let i := a.r.k - 1
    have hi : i+1 = a.r.k := Nat.sub_add_cancel hr.steps
    have hi' : i < a.r.k := hi.le
    have ht' : t = a.r.logPoint (i+1) := by rw [hi]; exact ht
    have hf := h₂ a ha hr.origin i hi' (by rw [hi]; exact hp)
    dsimp only at hf
    rw [← ht',hi] at hf
    have hx : t ∈ a.r.arc i := ht'.symm ▸ a.r.arc_right i
    have hh := h₁ ha hr i hi' (fun j hj => hp j (hj.trans hi')) t hx
      (hc.restrict_earlier hi'.le hx le_rfl)
    have hn := a.i.length_pos.trans_eq ha
    refine (abs_sub_le _ (N*prefixVariance P a i t) _).trans_lt ?_
    have hm : |N*prefixVariance P a a.r.k t - N*prefixVariance P a i t| ≤ tiny N := by
      rw [← mul_sub,abs_mul,abs_of_pos hn]
      exact (mul_le_mul_of_nonneg_left hf hn.le).trans_eq
        (by rw [← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul])
    exact (add_lt_add (hm.trans_lt h₃) hh).trans_eq (add_halves ε)
  exact (h₁ ha hr j hj hp t ht hc).trans (half_lt_self hε)

end Critical.Shield.Method
