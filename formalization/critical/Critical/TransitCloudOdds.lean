import Critical.TransitCloudPanel

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance transitCloudOddsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem stopped_price (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (H : ℝ)
    (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn r
      p.Origin W φ L B → ∀ {e : ℕ},
      (∀ j < e, p.trusted (supply P) j) →
      Cloud.LocalPrice W φ p e κ (H+10) →
      m.StoppedPrice W φ i r hn hG e c (Real.exp (-(H+9)*i.length)) J := by
  obtain ⟨R,hr,hstable⟩ := m.stability_origin W φ prof hl hb
  obtain ⟨h,hsep⟩ := shrink q.setup (2*R+m.spreadAt φ L B R + m.separation φ L B) hκ
  have ha : 0 < groupRate β κ := lt_min (half_pos q.setup.beta) hκ
  obtain ⟨k,hk⟩ := exists_nat_gt ((|H|+10)/groupRate β κ)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  have hk'' : H+10 ≤ (k:ℝ)*groupRate β κ := by
    exact (add_le_add (le_abs_self H) le_rfl).trans ((div_lt_iff₀ ha).mp hk).le
  refine ⟨(h+1)*k*k,by positivity,?_⟩
  filter_upwards [hstable,eventually_ge_atTop (k:ℝ)] with N hN hN'
  intro i c x G hG hn r p hp e ht hs u t hu hpast hcard
  have hL : (k:ℝ) ≤ i.length := hN'.trans hp.start.low
  have he := m.several_stopped W φ i r hn hG hl hb hr hκ (hN hG hn r hp)
    hp.regular hs ht (hsep r) k hk' u t hu hpast hcard
  have he' : Real.exp (-groupRate β κ*i.length)^k ≤ Real.exp (-(H+10)*i.length) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk'' i.length_pos.le]
  refine he.trans ((add_le_add he' le_rfl).trans ?_)
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right (show 1+(k:ℝ) ≤ Real.exp i.length by
    linarith only [hL,Real.add_one_le_exp i.length]) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Critical.Shield.Method
