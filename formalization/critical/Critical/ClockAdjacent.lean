import Critical.ClockReading
import Critical.ClockVariation
import Critical.ClockFinite

/-!
§§9–10. Compare the detector at a single observation radius along a
path between two cutoffs. The only two uses of the clock expansion
are at the outer endpoints, independently of the number of switches.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open Filter Topology TwoLoop Modes
set_option maxHeartbeats 650000

variable {q : Chart} {i : Cutoff} {x K D δ c : ℝ} {j : ℕ}

def Adjacent (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) (K δ c : ℝ) : Prop :=
  ∃ (p r : Endpoint) (b : Partition K (scale j) δ c),
    q.Anchored i x j p ∧ q.Anchored i x (j+1) r ∧
    Measured p K (scale j) δ ∧ Measured r K (scale j) δ ∧
    p.run.time p.run.n = r.run.time r.run.n ∧
    FiniteTest (q.matrixAt i x j) (q.matrixAt i x (j+1)) p r K ∧
    b.Readings (q.matrixAt i x j) (q.matrixAt i x (j+1))
      (p.run.value p.run.n) (r.run.value r.run.n)

theorem FiniteTest.mono {G H : KineticMatrix} {p r : Endpoint}
    (h : FiniteTest G H p r K) (hD : K ≤ D) : FiniteTest G H p r D := by
  obtain ⟨f,hd,hf,hp,hr⟩ := h
  exact ⟨f,hd,fun z hz => (hf z hz).trans hD,hp,hr⟩

theorem Adjacent.step (h : q.Adjacent i x j K δ c) (hj : j < i.last)
    (hK : 1 ≤ K) (hD : K ≤ D) (hw : 12*(1+4*K^2) ≤ D) (hδ : 0 < δ) (hu : δ < 1/4)
    (hs : RangeOK K D (scale j) δ) (hc : SwitchOK K (scale j) δ c)
    (hb : q.PhysicalBounds i x j D) :
    q.ClockStep i x j (4*Endpoint.charge D * scale j ^ (-δ)) ∧
      MatrixStep (q.matrixAt i x j) (q.matrixAt i x (j+1))
        (4*Endpoint.charge D / lengthAt i (j+1)) := by
  obtain ⟨p,r,b,hp,hr,mp,mr,ht,hf,hm⟩ := h
  have hn := scale_pos j
  have hl : scale j ≤ lengthAt i (j+1) := by linarith only [hn,(lengthAt_succ hj).1]
  obtain ⟨hy,hg⟩ := hm.measure hc hK hw hs.large hδ hl (lengthAt_succ hj).2.le
  have hd := hK.trans hD
  have hpart := (hf.mono hD).bound hg hd hs.large hl hs.root
    (by linarith only [hu] : δ ≤ 1/2)
    (q.entries_matrixAt_mem_cube i x j) (q.entries_matrixAt_mem_cube i x (j+1))
  have hz := Endpoint.charge_ge hd
  have hz' := mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hn.le (-δ))
  constructor
  · obtain ⟨p',hp',hp₁,hp₂,hp₃,hp₄⟩ :=
      mp.price hp hj ⟨le_rfl,Nat.le_succ j⟩ hK hD hb hs
    obtain ⟨r',hr',hr₁,hr₂,hr₃,hr₄⟩ :=
      mr.price hr hj ⟨Nat.le_succ j,le_rfl⟩ hK hD hb hs
    refine ⟨p',r',hp',hr',?_,?_,?_,?_,?_⟩
    · rw [hp₁,hr₁,ht]
    all_goals rw [show 4*Endpoint.charge D * scale j ^ (-δ)/4 =
      Endpoint.charge D * scale j ^ (-δ) by ring]
    · exact hp₄
    · exact hr₄
    · rw [hp₁,hr₁]
      exact hy.trans hz'
    · rw [hp₂,hp₃,hr₂,hr₃]
      exact hpart.trans hz'
  · obtain ⟨U,V,hh⟩ := hg
    have hc' := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (show D ≤ 4*Endpoint.charge D by linarith only [hd,hz])
        (hn.le.trans hl)) (by norm_num : (0:ℝ) ≤ 3)
    refine ⟨U,V,fun i j hij => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hh i j hij
    exact ⟨h₁.trans hc',h₂.trans hc',h₃.trans hc'⟩

end Critical.Trajectory.Chart
