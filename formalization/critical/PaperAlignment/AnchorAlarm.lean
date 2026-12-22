import PaperAlignment.AnchorNear

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance anchorAlarmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)


theorem reference_trigger (a : HeatSymbol) (j : ℕ) (b : Sample (Space Ω)) (ω : Space Ω)
    (z x : UnitTorus) (hx : dist x z ≤ Real.sqrt (r.t (j+1)))
    (h : m.rawAmplitude W r a n j b ω x ≠ 0) : m.alarm r a n j b z ω := by
  let w := Real.sqrt (r.t (j+1))
  let v := m.probes w
  obtain ⟨y,hy,hF⟩ := (m.rawTest r a n j b).active m.d (Real.sqrt_pos.mpr (r.pos _))
    (m.input W r n j) ω x h
  refine ⟨y,(dist_triangle y x z).trans ?_,?_⟩
  · rw [dist_comm y x,two_mul]
    exact add_le_add hy hx
  · rcases le_or_gt (v.run b a (r.t (j+1)) (m.C*n*w) ω y) m.H with he | he
    · exact Or.inr (lt_of_not_ge (fun hh => hF (decision_zero m.pos (hd₀) he hh)))
    · exact Or.inl he

theorem reference_alarms (a : HeatSymbol) (hn : 0 < n) (b : Sample (Space Ω))
    (j : ℕ) (u : Fin (r.tiles j).n) :
    let f := m.rawRule W r a n
    (((f.paint r hn b).masks r).cell j).event u ⊆
      {ω | m.alarm r a n j (((f.flow r hn b).layer b j).start) ((r.tiles j).center u) ω} := by
  intro f ω hω
  obtain ⟨x,hx,h⟩ := ((f.paint r hn b).active_iff r j u ω).mp hω
  rw [f.equation] at h
  exact reference_trigger W m r a j _ ω _ x (by rw [← hx]; exact (r.tiles j).near x) h

/- The gap for the reference and the physical operator hold on the very
same random history of masks and insertions. -/
variable {G Gₐ : KineticMatrix}
  (hG : matrixCube G (1/8)) (hₐ : matrixCube Gₐ (1/8))
  (hn : 0 < n) (b₀ : Sample (Space Ω))

theorem reference_both (hnear : ∀ i j, |G i j - Gₐ i j| ≤ (n^4)⁻¹)
    (hb : 32*(n^4)⁻¹ ≤ (δ₀)/8)
    (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hg : b₀.ref.D = (matrixKinetic G hG).D) (hp : Principal b₀.ref)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b₀.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b₀.V ω u))
    (ω : Space Ω) (hc : τ*‖b₀.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*s.δ/2)*r.t j) :
    let a := matrixHeat Gₐ hₐ
    let f := (m.rawRule W r a n).flow r hn b₀
    Screen.Lower a (Screen.form (((f.layer b₀ j).start).A ω)) t (10*s.δ) ∧
    Screen.Lower (matrixHeat G hG) (Screen.form (((f.layer b₀ j).start).A ω)) t (10*s.δ) :=
  ⟨reference_gap W m r hG hn hₐ b₀ fit good hg hp hv ω hc j hj t hl hu,
    reference_near_gap W m r hG hn hₐ b₀ hG
      (fun i j => by rw [abs_sub_comm]; exact hnear i j) (by positivity) hb
      fit good hg hp hv ω hc j hj t hl hu⟩

end Critical.Shield.Frozen
