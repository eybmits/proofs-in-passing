module

import LiftedDetection

/-! Fail the audit if any principal result changes its axiom dependencies. -/

/-- info: 'PILoss.pt3_swap_tensor3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.pt3_swap_tensor3

/-- info: 'PILoss.pt3_swap_tensor3_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.pt3_swap_tensor3_pos

/-- info: 'PILoss.projector_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.projector_choi

/-- info: 'PILoss.complement_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.complement_factorization

/-- info: 'PILoss.complement_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.complement_pos

/-- info: 'PILoss.kl_traceless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.kl_traceless

/-- info: 'PILoss.averaged_projector_choi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.averaged_projector_choi

/-- info: 'PILoss.complement_kl_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.complement_kl_row

/-- info: 'PILoss.contract3_swap_tensor3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.contract3_swap_tensor3

/-- info: 'PILoss.contract3_tensor3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.contract3_tensor3

/-- info: 'PILoss.lifted_detection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.lifted_detection_zero

/-- info: 'PILoss.lifted_detection_of_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.lifted_detection_of_scalar

/-- info: 'PILoss.averaged_lifted_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.averaged_lifted_detection

/-- info: 'PILoss.averaged_rotated_lifted_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PILoss.averaged_rotated_lifted_detection
