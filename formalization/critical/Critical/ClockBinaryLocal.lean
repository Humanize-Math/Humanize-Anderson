import Critical.ClockBinarySource

/-! Three-slot estimates are enough to integrate the covariance errors on every retained arc. -/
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



structure SlotTerms (r : b.Retained) (G : KineticMatrix) (j : ℕ) (t A H : ℝ) : Prop where
  three : PairSize G t (triangleError r G j t) A
  along : ∀ k, |pointPair G t k (triangleError r G j t)| ≤ H/6400
  mixed : ∀ k, |Diagonal.readAt G t k (Diagonal.triangles r G j t k)| ≤ H/6400
  four : ThirdSize G t (boxError r G j t) H

def SlotSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    SlotTerms r G j t (pairPrice N C p.ω p.l p.u t) (thirdPrice N C p.ω p.l p.u t)

theorem PeelControl.slot_source (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        capAmount rates φ β J ≤ C/2*p.ω → p.ω ≤ 1 → b.p.a.ω = matrixSymbol G →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) → SlotSources p →
        ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
          Valid r j → 0 < r.profile j t → ∀ k,
          |Stable.pairCost r G k j t| ≤ C/256000/8 * Stable.weight (modeFloor N) p.ω p.l p.u t ∧
          |Diagonal.cost r G k j t| ≤ C/256000/8 * Stable.weight (modeFloor N) p.ω p.l p.u t := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    ((h.mean_contraction (scope:=scope) hb d).and ((h.transport (scope:=scope) hb d).and
      (h.diagonal_transport (scope:=scope) hb d)))
  obtain ⟨A,hA,hk⟩ := h.kinetic_speed (scope:=scope) hb d
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [hk,h.variance_speed (scope:=scope) hb d,threshold_eventually hA,hc,
    eventually_ge_atTop X,eventually_ge_atTop (1:ℝ)] with N h₁ h₂ h₃ hc hX' hN
  intro b hl hv C D K δ G r p hcap hω ha₀ hs hG hf
  have hn := zero_lt_one.trans_le hN
  have hw : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hN)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2.1) p.rate)
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  intro j hj t ht hu hvalid hpos k
  have hx := Ioo_subset_Icc_self ht
  obtain ⟨ha,hb⟩ := h₃ (r.logRadius 0) t
  obtain ⟨_,hh⟩ := h₁ b hl hv r j hj t hx
  have hd i l := (hh i l).trans ha
  have hz : |flux r j t/Real.sqrt G.det| ≤ threshold N (r.logRadius 0) t := by
    rw [abs_div,abs_of_pos p.jacobian]
    refine le_trans ?_ hb
    rw [div_le_iff₀ p.jacobian]
    exact (h₂ b hl hv r j hj t hx).trans
      ((show tiny N^750 = 2*tiny N^750*(1/2) by ring).le.trans
        (mul_le_mul_of_nonneg_left hjac (mul_nonneg zero_le_two (pow_nonneg (tiny_pos hn).le _))))
  obtain ⟨hp,hq,_⟩ := pair_margin hn hl hc p.unit p.rate hω hw he
    ((r.before hj).trans hx.1) hu.le
  obtain ⟨hm,hx₁,hx₂⟩ := hX _ (hX'.trans hl)
  have hh₁ := (hm b rfl hv ha₀ hs hG r hf.1 _ hj t hx hu.le k).1.trans hp
  have hh₂ : threshold b.p.i.length (r.logRadius 0) t ≤ thirdPrice N C p.ω p.l p.u t /6400 :=
    (threshold_mono hn hl _ _).trans (by linarith only [hq,(abs_nonneg _).trans hz])
  have hh₃ := (hx₁ b rfl hv r _ hj t ht p.cube k).1.trans hh₂
  have hh₄ := (hx₂ b rfl hv r _ hj t ht p.cube k).trans hh₂
  have ho := hv.1.origin
  obtain ⟨_,h₃',h₄',_⟩ := hf.2.2 _ hj t ht hu
  have hh' := Diagonal.price (r.inputs ho hj hx) (r.stationary ho d.moving hj hx) hvalid ht hpos
    p.cube hd hz hq k (h₃' k) (h₄' k) hh₁ hh₃ hh₄
  rwa [show C/256000/8 * Stable.weight (modeFloor N) p.ω p.l p.u t =
    4*(thirdPrice N C p.ω p.l p.u t/6400) by unfold thirdPrice; ring]

end Critical.Shield.Method
