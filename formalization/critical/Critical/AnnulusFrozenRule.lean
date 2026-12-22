import Critical.AnnulusFrozenChoice
import Critical.MaskGeometry

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenRuleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

def test (a : HeatSymbol) (n : ℝ) (j : ℕ) (b : Sample Z) :=
  let w := Real.sqrt (r.t (j+1))
  guarded (m.probes w) b a (pick (hd₀) s.small a) (r.pos (j+1)) (m.width.B*w) (m.C*n*w) m.H (δ₀)

def rule (a : HeatSymbol) (n : ℝ) : Rule (Space Ω) where
  m j b := (test m r a n j b).mask m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (m.input W r n j)
  meas j b := (test m r a n j b).mask_measurable m.d _ _ (m.input_measurable W r n j)
  range j b := (test m r a n j b).mask_range m.d _ _

theorem fixed_is_fixed (hd : 0 < δ) (hu : δ ≤ 1/8) :
    pick hd hu (fixed hd hu) = fixed hd hu := by
  apply pinned
  intro k
  rw [freq, show 1+(1-δ/64)*frequency k-(1+frequency k) = -(δ/64*frequency k) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (Blend.frequency_nonneg k))]

theorem fixed_choice (j : ℕ) (b : Sample Z) :
    (m.test r (fixed (hd₀) s.small) n j b).F =
      (m.rawTest r (fixed (hd₀) s.small) n j b).F := by
  funext z x
  simp only [Method.test,Method.rawTest,Method.sensorRef,guarded,Probes.choice,fixed_is_fixed,
    min_self]

theorem fixed_rule_eq :
    m.rule W r (fixed (hd₀) s.small) n = m.rawRule W r (fixed (hd₀) s.small) n := by
  unfold Method.rule Method.rawRule
  congr 1
  funext j b z
  ext x
  simp only [Method.amplitude,Method.rawAmplitude,Choice.mask,ContinuousMap.coe_mk,
    Choice.smooth,fixed_choice]

theorem clean (a : HeatSymbol) (j : ℕ) (b : Sample Z) (z : Z)
    (hg : Screen.Lower a (Screen.form (b.A z)) (r.t (j+1)) (δ₀)) :
    (test m r a n j b).F z = (m.rawTest r (pick (hd₀) s.small a) n j b).F z :=
  guarded_eq _ _ (r.pos _) _ _ _ (above (hd₀) s.small a) (hd₀) z hg

theorem fixed_test (a : HeatSymbol) (j : ℕ) (b : Sample Z) (z : Z)
    (h : Close (δ₀) a)
    (hg : Screen.Lower a (Screen.form (b.A z)) (r.t (j+1)) (δ₀)) :
    (test m r a n j b).F z = (m.rawTest r (fixed (hd₀) s.small) n j b).F z := by
  rw [clean m r a j b z hg,pinned _ _ h]

theorem triggered (a : HeatSymbol) (j : ℕ) (b : Sample (Space Ω)) (z : Space Ω)
    (y x : UnitTorus) (hx : dist x y ≤ Real.sqrt (r.t (j+1)))
    (h : (rule W m r a n).m j b z x ≠ 0) : m.alarm r a n j b y z := by
  let w := Real.sqrt (r.t (j+1))
  obtain ⟨u,hu,h₀⟩ := (test m r a n j b).active m.d (Real.sqrt_pos.mpr (r.pos _))
    (m.input W r n j) z x h
  refine ⟨u,(dist_triangle u x y).trans ?_,?_⟩
  · rw [dist_comm u x,two_mul]
    exact add_le_add hu hx
  rcases le_or_gt ((m.probes w).run b a (r.t (j+1)) (m.C*n*w) z u) m.H with he | he
  · exact Or.inr (lt_of_not_ge (fun hh => h₀ (guarded_silent (m.probes w) b (r.pos _) _ _ _
      (above (hd₀) s.small a) (hd₀) m.pos z u he hh)))
  · exact Or.inl he

theorem alarms (a : HeatSymbol) (hn : 0 < n) (b : Sample (Space Ω))
    (j : ℕ) (u : Fin (r.tiles j).n) :
    let f := rule W m r a n
    (((f.paint r hn b).masks r).cell j).event u ⊆
      {ω | m.alarm r a n j (((f.flow r hn b).layer b j).start) ((r.tiles j).center u) ω} := by
  intro f ω hω
  obtain ⟨x,hx,h⟩ := ((f.paint r hn b).active_iff r j u ω).mp hω
  rw [f.equation] at h
  exact triggered W m r a j _ ω _ x (by rw [← hx]; exact (r.tiles j).near x) h

end Critical.Shield.Frozen

