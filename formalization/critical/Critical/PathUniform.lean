import Critical.PathWindow

/-! The same induction supplies all site probabilities and mass
histories needed for the two-cutoff observation. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ) (u : ℝ)

namespace WindowTests
variable {q φ W d B s m mesh align u}
  (h : q.WindowTests φ W d B s m mesh align u)

include h
theorem alarms (hT : TalentiSharpSobolev4) :
    q.Alarms φ W u B s m := by
  obtain ⟨_,_,test⟩ := h.tests
  refine ⟨h.basis,?_,?_⟩
  · intro R hR
    obtain ⟨scope,J,hj,hJ,hp,ha,_⟩ := test R hR
    obtain ⟨T,ht⟩ := ha.uniform hT h.high hj hJ
    filter_upwards [hp.terminal,(Cutoff.length_tendsto (u := u)).eventually
      (eventually_ge_atTop T)] with i hi hi'
    intro b hb
    exact (ht _ _ _ _ _ hi' (hi b hb)).1
  · intro R hR
    obtain ⟨scope,J,hj,hJ,hp,ha,_⟩ := test R hR
    obtain ⟨T,ht⟩ := ha.uniform hT h.high hj hJ
    filter_upwards [hp.recorded,Seed.record_limit T] with j hj' hs
    filter_upwards [hj',hs] with i hi hh
    intro b hb k hk x p hv
    have hl : T ≤ p.i.length := by rw [p.size.length]; exact hh k hk
    exact (ht _ _ _ _ _ hl (hi b hb k hk hv)).1

theorem history (hT : TalentiSharpSobolev4) :
    q.HistoryPaths φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.tests
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨scope,M,hm,hM,_,ha,_,A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,?_⟩
  obtain ⟨T,ht⟩ := ha.uniform hT h.high hm hM
  have hu : q.UniformAlarms φ W d B s m scope T := by
    intro N i c x G hG hl hv
    exact (ht _ _ _ _ _ hl hv).1
  filter_upwards [hh,scale_tendsto.eventually (eventually_ge_atTop T)] with j hj htop
  have htop' := htop.trans (scale_mono (Nat.le_succ j))
  filter_upwards [hj] with t hp'
  intro a a' ha ha'
  obtain ⟨hy,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨hy,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hz⟩ := h₂ h
    exact ⟨hm,q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) j hu htop' hx,
      q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hu htop' hz⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,q.scoped_cross φ W d B s m mesh scope align _ _ j j hu htop hd⟩

theorem joint (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    q.JointPaths φ (Seed.copy W 0) u (q.physicalDirections φ W d B s m mesh align) :=
  ((h.history hT).rows hB h.profiles h.basis.normalized).paths hB h.basis.normalized

end WindowTests

end Critical.Trajectory.Chart
