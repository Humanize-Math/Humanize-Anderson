import Critical.LoopLow

/-! Uniform conversion of the two lower endpoint expansions
to the clock reading used by the strip comparison. The same
constant B serves every run and every admissible physical mass. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return

structure LowerReading (m : UnitTorusMollifier) (e : Endpoint) (x : Body)
    (K N δ : ℝ) : Prop where
  times : Window N (Real.exp (e.run.time 0 + e.L))
  expansion : ∃ Q, matrixCube Q (2/Real.sqrt N) ∧ Low m e Q x.1 K (N^(-δ))
  trace : e.TraceTest K (N^(-δ))
  observe : Nonempty (e.run.Observations K N δ)

def Calibrate (m : UnitTorusMollifier) (B N K δ : ℝ) : Prop :=
  ∀ {M β J : ℝ} {e : Endpoint} {x : Body}, N ≤ M → β ≤ 1 →
    Body.Safe β J M x → Body.AtPoint e M x → LowerReading m e x K N δ →
    Chart.Measured (e.adjust B) K N δ

theorem finite_readings (m : UnitTorusMollifier) :
    ∃ B K₀ : ℝ, ∀ᶠ N in atTop, ∀ K ≥ K₀, ∀ δ ∈ Ioc (0:ℝ) (1/100),
      Calibrate m B N K δ := by
  obtain ⟨B,hB⟩ := uniform_part m
  refine ⟨B,max (6*Return.allowance m B) (6*(4+|B|)),?_⟩
  filter_upwards [hB,eventually_ge_atTop (4096^2:ℝ)] with N hu hn
  intro K hk δ hd M β J e x hm hb hx he hw
  obtain ⟨ha,hk'⟩ := max_le_iff.mp hk
  have hK : 1 ≤ K := by linarith only [hk',abs_nonneg B]
  have hp : 1 ≤ N := by linarith only [hn]
  have h₀ := zero_lt_one.trans_le hp
  have h₁ := hm.trans_eq he.length.symm
  obtain ⟨hq,he',_⟩ := he.bounds hx hb h₀ hm
  obtain ⟨Q,hQ,hc⟩ := hw.expansion
  obtain ⟨_,hz⟩ := hu h₁ hw.times hd.2 hQ (hx.strip_cube h₀ hm) e.hD he' he.leading
  refine ⟨?_,?_,cubic_of_low hn h₁ hd.1 hd.2 hk' hw.times hq he' ?_ hc,hw.trace,hw.observe⟩
  · exact (microscopic_time hp h₁ hd.2 hw.times).2.trans
      (le_mul_of_one_le_left (Real.log_nonneg hp) hK)
  · change |e.D*B| ≤ K
    rw [abs_mul,abs_of_pos e.hD]
    exact (mul_le_of_le_one_left (abs_nonneg _) he').trans
      (by linarith only [hk',abs_nonneg B])
  exact hz.trans (by linarith only
    [mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg h₀.le (-δ))])

end Critical.Trajectory
