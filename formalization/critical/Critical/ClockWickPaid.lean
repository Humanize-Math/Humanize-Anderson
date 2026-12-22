import Critical.ClockWickMargin

/-! Remove both differentiated coefficients from the list of contraction estimates. -/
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

structure Charged (r : b.Retained) (G : KineticMatrix) (j : ℕ) (t A H : ℝ) : Prop where
  three : PairSize G t (triangleError r G j t) A
  one : PairSize G t (meanError r G j t) A
  normalization : PairSize G t (transportError r j t) A
  two : ThirdSize G t (binaryError r G j t) H
  four : ThirdSize G t (boxError r G j t) H
  linear : ThirdSize G t (linearError r G j t) H

def ChargedSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    Charged r G j t (pairPrice N C p.ω p.l p.u t) (thirdPrice N C p.ω p.l p.u t)

theorem PeelControl.paid (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        capAmount rates φ β J ≤ C/2*p.ω → p.ω ≤ 1 →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        ChargedSources p → WickSources p := by
  obtain ⟨A,hA,hk⟩ := h.kinetic_speed (scope:=scope) hb d
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [hk,h.variance_speed (scope:=scope) hb d,threshold_eventually hA,hc,
    eventually_ge_atTop (1:ℝ)] with N h₁ h₂ h₃ hc hN
  intro b hl hv C D K δ G r p hcap hω hs hG hf
  have hn := zero_lt_one.trans_le hN
  have hw : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hN)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2.1) p.rate)
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  refine ⟨hf.1,hf.2.1,?_⟩
  intro j hj t ht hu
  have hx := Ioo_subset_Icc_self ht
  obtain ⟨ha,hb⟩ := h₃ (r.logRadius 0) t
  obtain ⟨hr,hh⟩ := h₁ b hl hv r j hj t hx
  have hd i l := (hh i l).trans ha
  have hz : |flux r j t/Real.sqrt G.det| ≤ threshold N (r.logRadius 0) t := by
    rw [abs_div,abs_of_pos p.jacobian]
    refine le_trans ?_ hb
    rw [div_le_iff₀ p.jacobian]
    exact (h₂ b hl hv r j hj t hx).trans
      ((show tiny N^750 = 2*tiny N^750*(1/2) by ring).le.trans
        (mul_le_mul_of_nonneg_left hjac (mul_nonneg zero_le_two (pow_nonneg (tiny_pos hn).le _))))
  have h₀ := (abs_nonneg _).trans hz
  have h₄ := moving_pair p.cube hs hr h₀ hd hz
  have h₅ := moving_third p.cube h₀ hd hz
  obtain ⟨hp,hq⟩ := margin (u:=p.u) hn hc p.unit p.rate hω hw he ((r.before hj).trans hx.1)
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := hf.2.2 _ hj t ht hu
  exact ⟨a₁,a₂,a₃,fun k => ⟨(h₄ k).1.trans hp,fun i l => ((h₄ k).2 i l).trans hp⟩,
    a₄,a₅,a₆,fun k => (h₅ k).trans hq⟩

theorem PeelControl.charged_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) → p.ω ≤ 1 →
        ChargedSources p → LocalSources p := by
  filter_upwards [h.wick_sources (scope:=scope) hb d hδ,h.paid (scope:=scope) hb d]
    with N hp hj
  intro b hl hu hv C D K G r p hC hk hcap hs hG hω hf
  exact hp b hl hu hv p hC hk hcap hs hG (hj b hl hv p hcap hω hs hG hf)

end Critical.Shield.Method
