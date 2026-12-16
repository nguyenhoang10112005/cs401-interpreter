(* Harry Nguyen, Huy Phan, Hoa Nguyen, Duc The Bui *)

(*
 * string_of_file : string -> string
 * REQUIRES: The input is the name of a valid file that exists.
 * ENSURES: Reads the entire contents of the file and returns it as a single string.
 *)
let string_of_file = Fun.flip In_channel.with_open_bin In_channel.input_all
